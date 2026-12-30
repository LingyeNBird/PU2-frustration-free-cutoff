module

public import PU2.QutritRank5

@[expose] public section


/-!
# PU2.QutritRank5Complete: Complete Branch-3 & Periodic-5 Closures for Qutrit Rank 5 (`dim K = 4`)

Closes all remaining gaps of Qutrit (`d = 3`) Rank 5 (`dim K = 4`):
1. **Universal Sub-Kernel Traps** (`subkernel_trap_dimK4_ff6`, `subkernel_trap_dimK4_per5`) and
   **Periodic-5 Dim-≤2 & Non-`so₃` Closures** (`per5_dim_le_two_branch_ff`,
   `qutrit_dimK_four_g3_three_non_so3_per5_ff`).
2. **Bounded-Rank-2 `4 × 3` Matrix-Space Classification** (`bounded_rank2_mat43_compression`) and
   complete closure of **Branch 3A (`dim K = 4, g_3 = 3, g_4 ≥ 4`)** for both open `L = 6` and
   periodic `L = 5` (`qutrit_dimK_four_g3_three_g4_ge_four_ff`).
3. **Branch 3B (`dim K = 4, g_3 = 3, g_4 = 3`) Singular Space Elimination**:
   - Compression-space elimination (`qutrit_dimK_four_g3_three_comp_ff`),
   - Complete classification of subspaces `V ≤ M₃(ℂ)` with `dim(so₃ · V) ≤ 4`
     (`so3_mul_subspace_dim_le_four_classify`),
   - Unconditional **`so₃` elimination** (`qutrit_dimK_four_g3_three_so3_ff`),
   - Unified **100% Unconditional Branch-3 (`g_3 = 3`) Closure** for both 1D open `L = 6` and
     1D periodic `L = 5` (`qutrit_dimK_four_g3_three_complete_ff`).
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder

/-! ### Part 1: Shared Utilities, Sub-Kernel Traps, and Periodic-5 Reductions -/

private lemma snoc_zero_eq_c {d n : ℕ} (s : Fin (n + 1) → Fin d) (c : Fin d) :
    Fin.snoc (α := fun _ => Fin d) s c 0 = s 0 :=
  Fin.snoc_castSucc (α := fun _ => Fin d) c s 0

private lemma tail_snoc_eq_c {d n : ℕ} (s : Fin (n + 1) → Fin d) (c : Fin d) :
    Fin.tail (Fin.snoc (α := fun _ => Fin d) s c) = Fin.snoc (α := fun _ => Fin d) (Fin.tail s) c := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [Fin.tail, Fin.succ_last, Fin.snoc_last]
  · intro j
    simp only [Fin.tail, Fin.snoc_castSucc]
    rw [Fin.succ_castSucc, Fin.snoc_castSucc]

private lemma rev_mem_gs_c {d n : ℕ} {h : TwoQuditOp d}
    {Φ : QState d (Fin n)} (hΦ : Φ ∈ GroundSpace1DOpenQ h n) :
    (fun s : Fin n → Fin d => Φ (fun i => s i.rev)) ∈ GroundSpace1DOpenQ (revOp h) n := by
  intro i hi
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  rw [applyTwoSiteQ_eq_zero_iff (revOp h) hne]; intro t
  rw [mem_opKerQ_revOp_iff]
  let j : Fin n := ⟨n - 2 - i.val, by omega⟩
  have hj : j.val + 1 < n := by dsimp [j]; omega
  have hnej : j ≠ ⟨j.val + 1, hj⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  have hsat := (applyTwoSiteQ_eq_zero_iff h hnej Φ).mp (hΦ j hj) (fun k => t k.rev)
  have heq : (fun p : Fin d × Fin d => sliceQ (fun s => Φ (fun k => s k.rev)) i ⟨i.val + 1, hi⟩ t (p.2, p.1)) =
      sliceQ Φ j ⟨j.val + 1, hj⟩ (fun k => t k.rev) := by
    ext ⟨a, b⟩
    simp only [sliceQ]
    congr 1; funext k
    simp only [setTwoQ]
    have hrev_j : j.rev = ⟨i.val + 1, hi⟩ := by apply Fin.ext; simp [Fin.rev, j]; omega
    have hrev_j1 : (⟨j.val + 1, hj⟩ : Fin n).rev = i := by apply Fin.ext; simp [Fin.rev, j]; omega
    by_cases hkj : k = j
    · subst hkj; rw [hrev_j]; simp [hne.symm]
    · by_cases hkj1 : k = ⟨j.val + 1, hj⟩
      · subst hkj1; rw [hrev_j1]; simp [hkj]
      · have hk1 : k.rev ≠ i := fun e => hkj1 (by rw [← Fin.rev_rev k, e, ← hrev_j1, Fin.rev_rev])
        have hk2 : k.rev ≠ ⟨i.val + 1, hi⟩ := fun e => hkj (by rw [← Fin.rev_rev k, e, ← hrev_j, Fin.rev_rev])
        simp [hkj, hkj1, hk1, hk2]
  rw [heq]; exact hsat

private lemma finrank_gs_revOp_c {d : ℕ} (h : TwoQuditOp d) (n : ℕ) :
    Module.finrank ℂ (GroundSpace1DOpenQ (revOp h) n) =
      Module.finrank ℂ (GroundSpace1DOpenQ h n) := by
  have hrr : revOp (revOp h) = h := by ext ⟨a, b⟩ ⟨c, e⟩; simp [revOp]
  let eG : GroundSpace1DOpenQ h n ≃ₗ[ℂ] GroundSpace1DOpenQ (revOp h) n :=
    { toFun := fun Φ => ⟨fun s => Φ.val (fun i => s i.rev), rev_mem_gs_c Φ.2⟩
      invFun := fun Φ => ⟨fun s => Φ.val (fun i => s i.rev), by
        have h1 := rev_mem_gs_c Φ.2; rwa [hrr] at h1⟩
      left_inv := fun Φ => by apply Subtype.ext; ext s; simp
      right_inv := fun Φ => by apply Subtype.ext; ext s; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact eG.symm.finrank_eq

private lemma finrank_opKerQ_revOp_c {d : ℕ} (h : TwoQuditOp d) :
    Module.finrank ℂ (opKerQ (revOp h)) = Module.finrank ℂ (opKerQ h) := by
  let eK : opKerQ h ≃ₗ[ℂ] opKerQ (revOp h) :=
    { toFun := fun M => ⟨fun p => M.val (p.2, p.1), (mem_opKerQ_revOp_iff h _).mpr M.2⟩
      invFun := fun M => ⟨fun p => M.val (p.2, p.1), (mem_opKerQ_revOp_iff h _).mp M.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact eK.symm.finrank_eq

private lemma isFF1DPeriodicQ_revOp_iff {d L : ℕ} (hL : 2 ≤ L) (h : TwoQuditOp d) :
    IsFF1DPeriodicQ (revOp h) L ↔ IsFF1DPeriodicQ h L := by
  have hdir : ∀ h' : TwoQuditOp d, IsFF1DPeriodicQ h' L → IsFF1DPeriodicQ (revOp h') L := by
    rintro h' ⟨Ψ, hΨ_ne, hΨ_sat⟩
    let Φ : QState d (Fin L) := fun s => Ψ (fun i => s i.rev)
    have hΦ_ne : Φ ≠ 0 := by
      intro h0; apply hΨ_ne; ext s
      have h1 := congr_fun h0 (fun i => s i.rev)
      simpa [Φ, Fin.rev_rev] using h1
    refine ⟨Φ, hΦ_ne, fun i => ?_⟩
    let i1 : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    have hne_i : i ≠ i1 := by
      intro e; have hv := congr_arg Fin.val e; dsimp [i1] at hv
      by_cases hlt : i.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have heq : i.val + 1 = L := by omega
        rw [heq, Nat.mod_self] at hv; omega
    rw [applyTwoSiteQ_eq_zero_iff (revOp h') hne_i]; intro t; rw [mem_opKerQ_revOp_iff]
    let j : Fin L := i1.rev
    let j1 : Fin L := ⟨(j.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    have hj1_eq : j1 = i.rev := by
      apply Fin.ext; dsimp [j1, j, i1, Fin.rev]
      by_cases hlt : i.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt]
        have hlt2 : L - (i.val + 1 + 1) + 1 < L := by omega
        rw [Nat.mod_eq_of_lt hlt2]; omega
      · have heq : i.val + 1 = L := by omega
        rw [heq, Nat.mod_self]
        have heq2 : L - (0 + 1) + 1 = L := by omega
        rw [heq2, Nat.mod_self]; omega
    have hne_j : j ≠ j1 := by
      intro e; apply hne_i; rw [hj1_eq] at e; exact Fin.rev_injective e.symm
    have hsat := (applyTwoSiteQ_eq_zero_iff h' hne_j Ψ).mp (hΨ_sat j) (fun k => t k.rev)
    have hslice : (fun p : Fin d × Fin d => sliceQ Φ i i1 t (p.2, p.1)) =
        sliceQ Ψ j j1 (fun k => t k.rev) := by
      ext ⟨a, b⟩; simp only [sliceQ, Φ]; congr 1; funext k; simp only [setTwoQ]
      have hkj_iff : k = j ↔ k.rev = i1 := by
        constructor <;> intro e
        · subst e; simp [j]
        · rw [← Fin.rev_rev k, e]
      have hkj1_iff : k = j1 ↔ k.rev = i := by
        constructor <;> intro e
        · subst e; rw [hj1_eq, Fin.rev_rev]
        · rw [hj1_eq, ← e, Fin.rev_rev]
      by_cases h1 : k = j
      · subst h1; have hr := hkj_iff.mp rfl; simp [hr, hne_i.symm]
      · have hr1 : k.rev ≠ i1 := fun e => h1 (hkj_iff.mpr e)
        by_cases h2 : k = j1
        · subst h2; have hr2 := hkj1_iff.mp rfl; simp [hr2, h1]
        · have hr2 : k.rev ≠ i := fun e => h2 (hkj1_iff.mpr e)
          simp [h1, h2, hr1, hr2]
    rw [hslice]; exact hsat
  constructor
  · intro hr
    have hrr : revOp (revOp h) = h := by ext ⟨a, b⟩ ⟨c, e⟩; simp [revOp]
    have := hdir (revOp h) hr; rwa [hrr] at this
  · exact hdir h

private lemma isFF1DOpenQ_of_isFF1DPeriodicQ_c {d L : ℕ} (h : TwoQuditOp d)
    (hper : IsFF1DPeriodicQ h L) : IsFF1DOpenQ h L := by
  rcases hper with ⟨Ψ, hΨ_ne, hΨ_sat⟩
  refine ⟨Ψ, hΨ_ne, fun i hi => ?_⟩
  have hmod : (⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨i.val + 1, hi⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hi)
  rw [← hmod]; exact hΨ_sat i

private lemma shift_periodic5 {d : ℕ} {h : TwoQuditOp d} {ψ : QState d (Fin 5)}
    (hψ : ∀ i : Fin 5, applyTwoSiteQ h i ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ ψ = 0) :
    ∀ i : Fin 5, applyTwoSiteQ h i ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
      (fun s => ψ (fun k => s ⟨(k.val + 4) % 5, Nat.mod_lt _ (by decide)⟩)) = 0 := by
  intro i
  have hne : i ≠ ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ := by fin_cases i <;> decide
  rw [applyTwoSiteQ_eq_zero_iff h hne]; intro t
  let j : Fin 5 := ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
  have hnej : j ≠ ⟨(j.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ := by fin_cases i <;> decide
  have hsat := (applyTwoSiteQ_eq_zero_iff h hnej ψ).mp (hψ j)
    (fun k => t ⟨(k.val + 4) % 5, Nat.mod_lt _ (by decide)⟩)
  convert hsat using 1
  ext ⟨a, b⟩; simp only [sliceQ]; congr 1; funext k
  fin_cases i <;> fin_cases k <;> simp [j, setTwoQ]

/-- Left 2-site slice span of `G_3(h)`: `K_L(h) = span { Φ(·, ·, c) : Φ ∈ G_3, c } ≤ opKerQ h`. -/
def sliceSpanL3 {d : ℕ} (h : TwoQuditOp d) : Submodule ℂ (TwoQudit d) :=
  Submodule.span ℂ { M : TwoQudit d | ∃ Φ ∈ GroundSpace1DOpenQ h 3, ∃ c : Fin d,
    M = fun p => Φ ![p.1, p.2, c] }

/-- Right 2-site slice span of `G_3(h)`: `K_R(h) = span { Φ(a, ·, ·) : Φ ∈ G_3, a } ≤ opKerQ h`. -/
def sliceSpanR3 {d : ℕ} (h : TwoQuditOp d) : Submodule ℂ (TwoQudit d) :=
  Submodule.span ℂ { M : TwoQudit d | ∃ Φ ∈ GroundSpace1DOpenQ h 3, ∃ a : Fin d,
    M = fun p => Φ ![a, p.1, p.2] }

lemma sliceSpanL3_le_opKerQ {d : ℕ} (h : TwoQuditOp d) : sliceSpanL3 h ≤ opKerQ h := by
  rw [sliceSpanL3, Submodule.span_le]
  rintro _ ⟨Φ, hΦ, c, rfl⟩
  have hsat := (applyTwoSiteQ_eq_zero_iff h (by decide : (0 : Fin 3) ≠ ⟨1, by decide⟩) Φ).mp
    (hΦ 0 (by decide)) ![c, c, c]
  have heq : (fun p : Fin d × Fin d => Φ ![p.1, p.2, c]) = sliceQ Φ 0 ⟨1, by decide⟩ ![c, c, c] := by
    ext ⟨a, b⟩; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
  rwa [heq]

lemma sliceSpanR3_le_opKerQ {d : ℕ} (h : TwoQuditOp d) : sliceSpanR3 h ≤ opKerQ h := by
  rw [sliceSpanR3, Submodule.span_le]
  rintro _ ⟨Φ, hΦ, a, rfl⟩
  have hsat := (applyTwoSiteQ_eq_zero_iff h (by decide : (1 : Fin 3) ≠ ⟨2, by decide⟩) Φ).mp
    (hΦ 1 (by decide)) ![a, a, a]
  have heq : (fun p : Fin d × Fin d => Φ ![a, p.1, p.2]) = sliceQ Φ 1 ⟨2, by decide⟩ ![a, a, a] := by
    ext ⟨b, c⟩; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
  rwa [heq]

/-- If `dim sliceSpanL3 h ≤ 2` and `IsFF1DOpenQ h 5`, then `∀ L, IsFF1DOpenQ h L`! -/
theorem sliceSpanL3_dim_le_two_imp_ff {d : ℕ} (h : TwoQuditOp d)
    (hdim : Module.finrank ℂ (sliceSpanL3 h) ≤ 2) (h5 : IsFF1DOpenQ h 5) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  rcases h5 with ⟨Ψ, hΨ_ne, hΨ_mem⟩
  have hex : ∃ s₀ : Fin 5 → Fin d, Ψ s₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hΨ_ne (funext hall)
  rcases hex with ⟨s₀, hs₀⟩
  let c₀ : Fin d := s₀ 4
  let φ : QState d (Fin 4) := fun u => Ψ ![u 0, u 1, u 2, u 3, c₀]
  have hφ_ne : φ ≠ 0 := by
    intro h0; apply hs₀
    have h1 := congr_fun h0 ![s₀ 0, s₀ 1, s₀ 2, s₀ 3]
    have heq : ![s₀ 0, s₀ 1, s₀ 2, s₀ 3, c₀] = s₀ := by funext k; fin_cases k <;> rfl
    simpa [φ, heq] using h1
  let hS := opOfSubspace (sliceSpanL3 h)
  have hkerS : opKerQ hS = sliceSpanL3 h := opKerQ_opOfSubspace _
  have hwin0 : ∀ x y : Fin d, (fun w : Fin 3 → Fin d => Ψ ![w 0, w 1, w 2, x, y]) ∈
      GroundSpace1DOpenQ h 3 := fun x y => by
    have h3 := snoc_mem_groundSpace1DOpenQ (snoc_mem_groundSpace1DOpenQ hΨ_mem y) x
    convert h3 using 1; ext w; congr 1; funext k; fin_cases k <;> rfl
  have hwin1 : ∀ x y : Fin d, (fun w : Fin 3 → Fin d => Ψ ![x, w 0, w 1, w 2, y]) ∈
      GroundSpace1DOpenQ h 3 := fun x y => by
    have h3 := cons_mem_groundSpace1DOpenQ (snoc_mem_groundSpace1DOpenQ hΨ_mem y) x
    convert h3 using 1; ext w; congr 1; funext k; fin_cases k <;> rfl
  have hwin2 : ∀ x y : Fin d, (fun w : Fin 3 → Fin d => Ψ ![x, y, w 0, w 1, w 2]) ∈
      GroundSpace1DOpenQ h 3 := fun x y => by
    have h3 := cons_mem_groundSpace1DOpenQ (cons_mem_groundSpace1DOpenQ hΨ_mem x) y
    convert h3 using 1; ext w; congr 1; funext k; fin_cases k <;> rfl
  have hS_ff4 : IsFF1DOpenQ hS 4 := by
    refine ⟨φ, hφ_ne, fun i hi => ?_⟩
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    rw [applyTwoSiteQ_eq_zero_iff hS hne]; intro t; rw [hkerS]
    fin_cases i
    · refine Submodule.subset_span ⟨_, hwin0 (t 3) c₀, t 2, ?_⟩
      ext ⟨a, b⟩; simp only [sliceQ, φ]; rfl
    · refine Submodule.subset_span ⟨_, hwin1 (t 0) c₀, t 3, ?_⟩
      ext ⟨a, b⟩; simp only [sliceQ, φ]; rfl
    · refine Submodule.subset_span ⟨_, hwin2 (t 0) (t 1), c₀, ?_⟩
      ext ⟨a, b⟩; simp only [sliceQ, φ]; rfl
    · simp at hi
  have hS_all := cutoff_1d_open_dimK_le_two hS (by rw [hkerS]; exact hdim) hS_ff4
  intro L
  exact isFF1DOpenQ_of_opKerQ_le (by rw [hkerS]; exact sliceSpanL3_le_opKerQ h) (hS_all L)

/-- If `dim sliceSpanR3 h ≤ 2` and `IsFF1DOpenQ h 5`, then `∀ L, IsFF1DOpenQ h L`! -/
theorem sliceSpanR3_dim_le_two_imp_ff {d : ℕ} (h : TwoQuditOp d)
    (hdim : Module.finrank ℂ (sliceSpanR3 h) ≤ 2) (h5 : IsFF1DOpenQ h 5) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  let swapMap : TwoQudit d ≃ₗ[ℂ] TwoQudit d :=
    { toFun := fun M p => M (p.2, p.1), invFun := fun M p => M (p.2, p.1),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hmap : (sliceSpanL3 (revOp h)).map swapMap.toLinearMap ≤ sliceSpanR3 h := by
    rw [sliceSpanL3, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨Φ, hΦ, c, rfl⟩, rfl⟩
    have hrr : revOp (revOp h) = h := by ext ⟨a, b⟩ ⟨c, e⟩; simp [revOp]
    have hΦ_rev : (fun s : Fin 3 → Fin d => Φ (fun i => s i.rev)) ∈ GroundSpace1DOpenQ h 3 := by
      have := rev_mem_gs_c hΦ; rwa [hrr] at this
    refine Submodule.subset_span ⟨_, hΦ_rev, c, ?_⟩
    ext ⟨a, b⟩
    change (fun p : Fin d × Fin d => Φ ![p.1, p.2, c]) (b, a) = Φ (fun i => ![c, a, b] i.rev)
    dsimp only; congr 1; funext k; fin_cases k <;> rfl
  have hdim_rev : Module.finrank ℂ (sliceSpanL3 (revOp h)) ≤ 2 := by
    have h1 := (Submodule.equivMapOfInjective swapMap.toLinearMap swapMap.injective
      (sliceSpanL3 (revOp h))).finrank_eq
    exact (h1.le.trans (Submodule.finrank_mono hmap)).trans hdim
  have h5_rev : IsFF1DOpenQ (revOp h) 5 := (isFF1DOpenQ_revOp_iff h 5).mpr h5
  have hff_rev := sliceSpanL3_dim_le_two_imp_ff (revOp h) hdim_rev h5_rev
  intro L; exact (isFF1DOpenQ_revOp_iff h L).mp (hff_rev L)

/-- **Universal Sub-Kernel Trap (Open `L = 6` or Periodic `L = 5`)**:
    For any qutrit `h` with `3 ≤ dim G_3(h)`, if BOTH `sliceSpanL3 h` and `sliceSpanR3 h` have
    dimension `≤ 3`, and `(IsFF1DOpenQ h 6 ∨ IsFF1DPeriodicQ h 5)`, then `∀ L, IsFF1DOpenQ h L`! -/
theorem subkernel_trap_dim3_ff (h : TwoQuditOp 3)
    (hdim3 : 3 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3))
    (hKL : Module.finrank ℂ (sliceSpanL3 h) ≤ 3)
    (hKR : Module.finrank ℂ (sliceSpanR3 h) ≤ 3)
    (hff : IsFF1DOpenQ h 6 ∨ IsFF1DPeriodicQ h 5) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  classical
  have h5 : IsFF1DOpenQ h 5 := by
    rcases hff with h6 | hper5
    · exact isFF1DOpenQ_mono (by decide : 5 ≤ 6) h6
    · exact isFF1DOpenQ_of_isFF1DPeriodicQ_c h hper5
  by_cases hKL2 : Module.finrank ℂ (sliceSpanL3 h) ≤ 2
  · exact sliceSpanL3_dim_le_two_imp_ff h hKL2 h5
  · by_cases hKR2 : Module.finrank ℂ (sliceSpanR3 h) ≤ 2
    · exact sliceSpanR3_dim_le_two_imp_ff h hKR2 h5
    · have hKL3 : Module.finrank ℂ (sliceSpanL3 h) = 3 := by omega
      have hKR3 : Module.finrank ℂ (sliceSpanR3 h) = 3 := by omega
      by_cases heq : sliceSpanL3 h = sliceSpanR3 h
      · let h' := opOfSubspace (sliceSpanL3 h)
        have hker' : opKerQ h' = sliceSpanL3 h := opKerQ_opOfSubspace _
        have hG3_le : GroundSpace1DOpenQ h 3 ≤ GroundSpace1DOpenQ h' 3 := by
          intro Φ hΦ i hi
          have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
          rw [applyTwoSiteQ_eq_zero_iff h' hne]; intro t; rw [hker']
          fin_cases i
          · refine Submodule.subset_span ⟨Φ, hΦ, t 2, ?_⟩
            ext ⟨a, b⟩; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
          · rw [heq]; refine Submodule.subset_span ⟨Φ, hΦ, t 0, ?_⟩
            ext ⟨a, b⟩; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
          · simp at hi
        have hdim3' : 3 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h' 3) :=
          hdim3.trans (Submodule.finrank_mono hG3_le)
        have hff' := qutrit_dimK_three_g3_ge_three_ff h' (by rw [hker', hKL3]) hdim3'
        intro L
        exact isFF1DOpenQ_of_opKerQ_le (by rw [hker']; exact sliceSpanL3_le_opKerQ h) (hff' L)
      · let Kmid : Submodule ℂ (TwoQudit 3) := sliceSpanL3 h ⊓ sliceSpanR3 h
        have hmid_le2 : Module.finrank ℂ Kmid ≤ 2 := by
          by_contra hgt; push Not at hgt
          have hle3 : Module.finrank ℂ Kmid ≤ 3 :=
            (Submodule.finrank_mono (inf_le_left : Kmid ≤ sliceSpanL3 h)).trans hKL3.le
          have h1 : Kmid = sliceSpanL3 h := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
          have h2 : Kmid = sliceSpanR3 h := Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
          exact heq (h1.symm.trans h2)
        let hmid := opOfSubspace Kmid
        have hker_mid : opKerQ hmid = Kmid := opKerQ_opOfSubspace _
        have hmid_ff4 : IsFF1DOpenQ hmid 4 := by
          rcases hff with ⟨Ψ, hΨ_ne, hΨ_mem⟩ | ⟨Ψ, hΨ_ne, hΨ_sat⟩
          · -- Open `L = 6`: interior 4 sites `(1, 2, 3, 4)` of `Ψ`!
            have hex : ∃ s₀ : Fin 6 → Fin 3, Ψ s₀ ≠ 0 := by
              by_contra hall; push Not at hall; exact hΨ_ne (funext hall)
            rcases hex with ⟨s₀, hs₀⟩
            let a₀ := s₀ 0; let c₀ := s₀ 5
            let φ : QState 3 (Fin 4) := fun u => Ψ ![a₀, u 0, u 1, u 2, u 3, c₀]
            have hφ_ne : φ ≠ 0 := by
              intro h0; apply hs₀
              have h1 := congr_fun h0 ![s₀ 1, s₀ 2, s₀ 3, s₀ 4]
              convert h1 using 1; congr 1; funext k; fin_cases k <;> rfl
            have hwin0 : ∀ c3 c4 c5 : Fin 3,
                (fun w : Fin 3 → Fin 3 => Ψ ![w 0, w 1, w 2, c3, c4, c5]) ∈ GroundSpace1DOpenQ h 3 := fun c3 c4 c5 => by
              have h3 := snoc_mem_groundSpace1DOpenQ (snoc_mem_groundSpace1DOpenQ (snoc_mem_groundSpace1DOpenQ hΨ_mem c5) c4) c3
              convert h3 using 1; ext w; congr 1; funext k; fin_cases k <;> rfl
            have hwin1 : ∀ a0 c4 c5 : Fin 3,
                (fun w : Fin 3 → Fin 3 => Ψ ![a0, w 0, w 1, w 2, c4, c5]) ∈ GroundSpace1DOpenQ h 3 := fun a0 c4 c5 => by
              have h3 := snoc_mem_groundSpace1DOpenQ (snoc_mem_groundSpace1DOpenQ (cons_mem_groundSpace1DOpenQ hΨ_mem a0) c5) c4
              convert h3 using 1; ext w; congr 1; funext k; fin_cases k <;> rfl
            have hwin2 : ∀ a0 a1 c5 : Fin 3,
                (fun w : Fin 3 → Fin 3 => Ψ ![a0, a1, w 0, w 1, w 2, c5]) ∈ GroundSpace1DOpenQ h 3 := fun a0 a1 c5 => by
              have h3 := snoc_mem_groundSpace1DOpenQ (cons_mem_groundSpace1DOpenQ (cons_mem_groundSpace1DOpenQ hΨ_mem a0) a1) c5
              convert h3 using 1; ext w; congr 1; funext k; fin_cases k <;> rfl
            have hwin3 : ∀ a0 a1 a2 : Fin 3,
                (fun w : Fin 3 → Fin 3 => Ψ ![a0, a1, a2, w 0, w 1, w 2]) ∈ GroundSpace1DOpenQ h 3 := fun a0 a1 a2 => by
              have h3 := cons_mem_groundSpace1DOpenQ (cons_mem_groundSpace1DOpenQ (cons_mem_groundSpace1DOpenQ hΨ_mem a0) a1) a2
              convert h3 using 1; ext w; congr 1; funext k; fin_cases k <;> rfl
            refine ⟨φ, hφ_ne, fun i hi => ?_⟩
            have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
            rw [applyTwoSiteQ_eq_zero_iff hmid hne]; intro t; rw [hker_mid]
            fin_cases i
            · exact ⟨Submodule.subset_span ⟨_, hwin1 a₀ (t 3) c₀, t 2, by
                  ext ⟨a, b⟩; simp only [sliceQ, φ]; rfl⟩,
                Submodule.subset_span ⟨_, hwin0 (t 2) (t 3) c₀, a₀, by
                  ext ⟨a, b⟩; simp only [sliceQ, φ]; rfl⟩⟩
            · exact ⟨Submodule.subset_span ⟨_, hwin2 a₀ (t 0) c₀, t 3, by
                  ext ⟨a, b⟩; simp only [sliceQ, φ]; rfl⟩,
                Submodule.subset_span ⟨_, hwin1 a₀ (t 3) c₀, t 0, by
                  ext ⟨a, b⟩; simp only [sliceQ, φ]; rfl⟩⟩
            · exact ⟨Submodule.subset_span ⟨_, hwin3 a₀ (t 0) (t 1), c₀, by
                  ext ⟨a, b⟩; simp only [sliceQ, φ]; rfl⟩,
                Submodule.subset_span ⟨_, hwin2 a₀ (t 0) c₀, t 1, by
                  ext ⟨a, b⟩; simp only [sliceQ, φ]; rfl⟩⟩
            · simp at hi
          · -- Periodic `L = 5`: every bond of `Ψ` sits in both a left 3-window and a right 3-window!
            let rotΨ (φ : QState 3 (Fin 5)) : QState 3 (Fin 5) :=
              fun s => φ (fun k => s ⟨(k.val + 4) % 5, Nat.mod_lt _ (by decide)⟩)
            have hrot1 := shift_periodic5 hΨ_sat
            have hrot2 := shift_periodic5 hrot1
            have hrot3 := shift_periodic5 hrot2
            have hrot4 := shift_periodic5 hrot3
            have hrot_open3 : ∀ (φ : QState 3 (Fin 5)),
                (∀ i : Fin 5, applyTwoSiteQ h i ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ φ = 0) →
                ∀ c3 c4 : Fin 3, (fun u : Fin 3 → Fin 3 => φ ![u 0, u 1, u 2, c3, c4]) ∈ GroundSpace1DOpenQ h 3 := by
              intro φ hφ c3 c4
              have h5' : φ ∈ GroundSpace1DOpenQ h 5 := fun i hi => by
                have hmod : (⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨i.val + 1, hi⟩ :=
                  Fin.ext (Nat.mod_eq_of_lt hi)
                rw [← hmod]; exact hφ i
              have h3 := snoc_mem_groundSpace1DOpenQ (snoc_mem_groundSpace1DOpenQ h5' c4) c3
              convert h3 using 1; ext u; congr 1; funext k; fin_cases k <;> rfl
            have hex : ∃ s₀ : Fin 5 → Fin 3, Ψ s₀ ≠ 0 := by
              by_contra hall; push Not at hall; exact hΨ_ne (funext hall)
            rcases hex with ⟨s₀, hs₀⟩
            let c₄ := s₀ 4
            let φ : QState 3 (Fin 4) := fun u => Ψ ![u 0, u 1, u 2, u 3, c₄]
            have hφ_ne : φ ≠ 0 := by
              intro h0; apply hs₀
              have h1 := congr_fun h0 ![s₀ 0, s₀ 1, s₀ 2, s₀ 3]
              convert h1 using 1; congr 1; funext k; fin_cases k <;> rfl
            refine ⟨φ, hφ_ne, fun i hi => ?_⟩
            have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
            rw [applyTwoSiteQ_eq_zero_iff hmid hne]; intro t; rw [hker_mid]
            fin_cases i
            · exact ⟨Submodule.subset_span ⟨_, hrot_open3 Ψ hΨ_sat (t 3) c₄, t 2, by
                  ext ⟨a, b⟩; simp only [sliceQ, φ]; rfl⟩,
                Submodule.subset_span ⟨_, hrot_open3 (rotΨ (rotΨ (rotΨ (rotΨ Ψ)))) hrot4 (t 2) (t 3), c₄, by
                  ext ⟨a, b⟩; simp only [sliceQ, φ, rotΨ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]⟩⟩
            · exact ⟨Submodule.subset_span ⟨_, hrot_open3 (rotΨ Ψ) hrot1 c₄ (t 0), t 3, by
                  ext ⟨a, b⟩; simp only [sliceQ, φ, rotΨ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]⟩,
                Submodule.subset_span ⟨_, hrot_open3 Ψ hΨ_sat (t 3) c₄, t 0, by
                  ext ⟨a, b⟩; simp only [sliceQ, φ]; rfl⟩⟩
            · exact ⟨Submodule.subset_span ⟨_, hrot_open3 (rotΨ (rotΨ Ψ)) hrot2 (t 0) (t 1), c₄, by
                  ext ⟨a, b⟩; simp only [sliceQ, φ, rotΨ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]⟩,
                Submodule.subset_span ⟨_, hrot_open3 (rotΨ Ψ) hrot1 c₄ (t 0), t 1, by
                  ext ⟨a, b⟩; simp only [sliceQ, φ, rotΨ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]⟩⟩
            · simp at hi
        have hff_mid := cutoff_1d_open_dimK_le_two hmid (by rw [hker_mid]; exact hmid_le2) hmid_ff4
        intro L
        exact isFF1DOpenQ_of_opKerQ_le (by rw [hker_mid]; exact inf_le_left.trans (sliceSpanL3_le_opKerQ h)) (hff_mid L)

/-- **Periodic-5 `dim G_4 = 2, dim G_5 = 1` Qubit Restriction Theorem**:
    If `dim G_4(h) = 2`, `dim G_5(h) = 1`, and `IsFF1DPeriodicQ h 5`, then `∀ L, IsFF1DOpenQ h L`! -/
theorem qutrit_g4_two_g5_one_per5_ff (h : TwoQuditOp 3)
    (hdim4 : Module.finrank ℂ (GroundSpace1DOpenQ h 4) = 2)
    (hdim5 : Module.finrank ℂ (GroundSpace1DOpenQ h 5) = 1)
    (hper5 : IsFF1DPeriodicQ h 5) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  classical
  rcases hper5 with ⟨Ψ, hΨ_ne, hΨ_sat⟩
  have hΨ_mem5 : Ψ ∈ GroundSpace1DOpenQ h 5 := fun i hi => by
    have hmod : (⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨i.val + 1, hi⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    rw [← hmod]; exact hΨ_sat i
  let TΨ : QState 3 (Fin 5) := fun s => Ψ (fun k => s ⟨(k.val + 4) % 5, Nat.mod_lt _ (by decide)⟩)
  have hTΨ_mem5 : TΨ ∈ GroundSpace1DOpenQ h 5 := fun i hi => by
    have hmod : (⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨i.val + 1, hi⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    rw [← hmod]; exact shift_periodic5 hΨ_sat i
  have hTΨ_eq : ∃ lam : ℂ, lam ≠ 0 ∧ TΨ = lam • Ψ := by
    let b5 : Module.Basis (Fin 1) ℂ (GroundSpace1DOpenQ h 5) :=
      Module.finBasisOfFinrankEq ℂ (GroundSpace1DOpenQ h 5) hdim5
    have hspan5 : ∀ φ ∈ GroundSpace1DOpenQ h 5, ∃ c : ℂ, φ = c • (b5 0).val := fun φ hφ => by
      refine ⟨b5.repr ⟨φ, hφ⟩ 0, ?_⟩
      have h1 := (b5.sum_repr ⟨φ, hφ⟩).symm; rw [Fin.sum_univ_one] at h1
      exact congr_arg Subtype.val h1
    obtain ⟨c1, hc1⟩ := hspan5 Ψ hΨ_mem5
    obtain ⟨c2, hc2⟩ := hspan5 TΨ hTΨ_mem5
    have hc1_ne : c1 ≠ 0 := fun h0 => hΨ_ne (by rw [hc1, h0, zero_smul])
    have hTΨ_ne : TΨ ≠ 0 := by
      intro h0; apply hΨ_ne; ext s
      have h1 := congr_fun h0 (fun k => s ⟨(k.val + 1) % 5, Nat.mod_lt _ (by decide)⟩)
      have heq : (fun k : Fin 5 => s ⟨(((k.val + 4) % 5) + 1) % 5, Nat.mod_lt _ (by decide)⟩) = s := by
        funext k; fin_cases k <;> rfl
      change Ψ (fun k => s ⟨(((k.val + 4) % 5) + 1) % 5, Nat.mod_lt _ (by decide)⟩) = 0 at h1
      rwa [heq] at h1
    have hc2_ne : c2 ≠ 0 := fun h0 => hTΨ_ne (by rw [hc2, h0, zero_smul])
    refine ⟨c2 * c1⁻¹, mul_ne_zero hc2_ne (inv_ne_zero hc1_ne), ?_⟩
    rw [hc2, hc1, smul_smul, mul_assoc, inv_mul_cancel₀ hc1_ne, mul_one]
  rcases hTΨ_eq with ⟨lam, hlam_ne, hTΨ_lam⟩
  let fib0 : (Fin 4 → Fin 3) → Qudit 3 := fun t a => Ψ (Fin.cons a t)
  let S : Submodule ℂ (Qudit 3) := Submodule.span ℂ (Set.range fib0)
  have hdimS_le2 : Module.finrank ℂ S ≤ 2 := by
    let b4 : Module.Basis (Fin 2) ℂ (GroundSpace1DOpenQ h 4) :=
      Module.finBasisOfFinrankEq ℂ (GroundSpace1DOpenQ h 4) hdim4
    let x0 : Qudit 3 := fun a => b4.repr ⟨fun t => Ψ (Fin.cons a t), cons_mem_groundSpace1DOpenQ hΨ_mem5 a⟩ 0
    let x1 : Qudit 3 := fun a => b4.repr ⟨fun t => Ψ (Fin.cons a t), cons_mem_groundSpace1DOpenQ hΨ_mem5 a⟩ 1
    let g2 : (Fin 2 → ℂ) →ₗ[ℂ] Qudit 3 :=
      { toFun := fun c => c 0 • x0 + c 1 • x1
        map_add' := fun _ _ => by ext a; simp; ring
        map_smul' := fun _ _ => by ext a; simp; ring }
    have hS_le : S ≤ LinearMap.range g2 := by
      rw [Submodule.span_le]; rintro _ ⟨t, rfl⟩
      refine ⟨![(b4 0).val t, (b4 1).val t], ?_⟩
      ext a
      have h1 := (b4.sum_repr ⟨fun t' => Ψ (Fin.cons a t'), cons_mem_groundSpace1DOpenQ hΨ_mem5 a⟩).symm
      rw [Fin.sum_univ_two] at h1
      have h2 := congr_fun (congr_arg Subtype.val h1) t
      simp only [g2, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, Submodule.coe_smul_of_tower,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        fib0, x0, x1] at h2 ⊢
      linear_combination h2.symm
    calc Module.finrank ℂ S ≤ Module.finrank ℂ (LinearMap.range g2) := Submodule.finrank_mono hS_le
      _ ≤ Module.finrank ℂ (Fin 2 → ℂ) := LinearMap.finrank_range_le g2
      _ = 2 := by simp
  have hex_S2 : ∃ S2 : Submodule ℂ (Qudit 3), S ≤ S2 ∧ Module.finrank ℂ S2 = 2 := by
    by_cases h2 : Module.finrank ℂ S = 2
    · exact ⟨S, le_rfl, h2⟩
    · obtain ⟨S', hS'⟩ := Submodule.exists_isCompl S
      have hsum := Submodule.finrank_add_eq_of_isCompl hS'
      have hdim3' : Module.finrank ℂ (Qudit 3) = 3 := by simp
      rw [hdim3'] at hsum
      let bS' := Module.finBasis ℂ S'
      let k_add := 2 - Module.finrank ℂ S
      have hk_le : k_add ≤ Module.finrank ℂ S' := by omega
      let T : Submodule ℂ (Qudit 3) :=
        Submodule.span ℂ (Set.range fun j : Fin k_add => (bS' ⟨j.val, by omega⟩ : Qudit 3))
      have hT_le : T ≤ S' := by rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact (bS' ⟨j.val, by omega⟩).2
      have hT_li : LinearIndependent ℂ (fun j : Fin k_add => (bS' ⟨j.val, by omega⟩ : Qudit 3)) := by
        have h1 : LinearIndependent ℂ (fun j : Fin k_add => bS' ⟨j.val, by omega⟩) :=
          bS'.linearIndependent.comp (fun j : Fin k_add => (⟨j.val, by omega⟩ : Fin (Module.finrank ℂ S')))
            (fun _ _ e => Fin.ext (by simpa using congr_arg Fin.val e))
        exact h1.map' S'.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
      have hT_dim : Module.finrank ℂ T = k_add := by rw [finrank_span_eq_card hT_li, Fintype.card_fin]
      have hinf : S ⊓ T = ⊥ := by rw [eq_bot_iff]; exact (inf_le_inf_left S hT_le).trans hS'.disjoint.le_bot
      refine ⟨S ⊔ T, le_sup_left, ?_⟩
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq S T
      rw [hinf, finrank_bot, add_zero, hT_dim] at hsup; omega
  rcases hex_S2 with ⟨S2, hS_le_S2, hdimS2⟩
  have hT : ∀ s0 s1 s2 s3 s4 : Fin 3, Ψ ![s4, s0, s1, s2, s3] = lam * Ψ ![s0, s1, s2, s3, s4] := fun s0 s1 s2 s3 s4 => by
    have h1 := congr_fun hTΨ_lam ![s0, s1, s2, s3, s4]
    have hvec : (fun k : Fin 5 => ![s0, s1, s2, s3, s4] ⟨(k.val + 4) % 5, Nat.mod_lt _ (by decide)⟩) =
        ![s4, s0, s1, s2, s3] := by funext k; fin_cases k <;> rfl
    change Ψ (fun k => ![s0, s1, s2, s3, s4] ⟨(k.val + 4) % 5, Nat.mod_lt _ (by decide)⟩) =
      lam * Ψ ![s0, s1, s2, s3, s4] at h1
    rwa [hvec] at h1
  have hfib_all : ∀ (a b c e : Fin 3),
      (fun x => Ψ ![x, a, b, c, e]) ∈ S2 ∧
      (fun x => Ψ ![a, x, b, c, e]) ∈ S2 ∧
      (fun x => Ψ ![a, b, x, c, e]) ∈ S2 ∧
      (fun x => Ψ ![a, b, c, x, e]) ∈ S2 ∧
      (fun x => Ψ ![a, b, c, e, x]) ∈ S2 := by
    intro a b c e
    have h0 : (fun x => Ψ ![x, a, b, c, e]) ∈ S2 := hS_le_S2 (Submodule.subset_span ⟨![a, b, c, e], rfl⟩)
    refine ⟨h0, ?_, ?_, ?_, ?_⟩
    · have heq : (fun x => Ψ ![a, x, b, c, e]) = lam • (fun x => Ψ ![x, b, c, e, a]) := by
        ext x; simp only [Pi.smul_apply, smul_eq_mul]; exact hT x b c e a
      rw [heq]; exact S2.smul_mem _ (hS_le_S2 (Submodule.subset_span ⟨![b, c, e, a], rfl⟩))
    · have heq : (fun x => Ψ ![a, b, x, c, e]) = (lam * lam) • (fun x => Ψ ![x, c, e, a, b]) := by
        ext x; simp only [Pi.smul_apply, smul_eq_mul]
        have h1 := hT b x c e a; have h2 := hT x c e a b; linear_combination h1 + lam * h2
      rw [heq]; exact S2.smul_mem _ (hS_le_S2 (Submodule.subset_span ⟨![c, e, a, b], rfl⟩))
    · have heq : (fun x => Ψ ![a, b, c, x, e]) = (lam⁻¹ * lam⁻¹) • (fun x => Ψ ![x, e, a, b, c]) := by
        ext x; simp only [Pi.smul_apply, smul_eq_mul]
        have h1 := hT a b c x e; have h2 := hT e a b c x
        field_simp [hlam_ne]; linear_combination -h2 - lam * h1
      rw [heq]; exact S2.smul_mem _ (hS_le_S2 (Submodule.subset_span ⟨![e, a, b, c], rfl⟩))
    · have heq : (fun x => Ψ ![a, b, c, e, x]) = lam⁻¹ • (fun x => Ψ ![x, a, b, c, e]) := by
        ext x; simp only [Pi.smul_apply, smul_eq_mul]
        have h1 := hT a b c e x; field_simp [hlam_ne]; linear_combination h1.symm
      rw [heq]; exact S2.smul_mem _ h0
  let K_res : Submodule ℂ (TwoQudit 3) := opKerQ h ⊓ tensorSubspace S2 S2
  let h_res : TwoQuditOp 3 := opOfSubspace K_res
  have hker_res : opKerQ h_res = K_res := opKerQ_opOfSubspace K_res
  have hres_ff5 : IsFF1DOpenQ h_res 5 := by
    refine ⟨Ψ, hΨ_ne, fun i hi => ?_⟩
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    rw [applyTwoSiteQ_eq_zero_iff h_res hne]; intro t; rw [hker_res]
    refine ⟨((applyTwoSiteQ_eq_zero_iff h hne Ψ).mp (hΨ_mem5 i hi)) t, ?_⟩
    show sliceQ Ψ i ⟨i.val + 1, hi⟩ t ∈ tensorSubspace S2 S2
    rw [mem_tensorSubspace_iff_slices]
    fin_cases i
    · exact ⟨fun b => by convert (hfib_all b (t 2) (t 3) (t 4)).1 using 1; ext a; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ],
        fun a => by convert (hfib_all a (t 2) (t 3) (t 4)).2.1 using 1; ext b; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]⟩
    · exact ⟨fun b => by convert (hfib_all (t 0) b (t 3) (t 4)).2.1 using 1; ext a; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ],
        fun a => by convert (hfib_all (t 0) a (t 3) (t 4)).2.2.1 using 1; ext b; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]⟩
    · exact ⟨fun b => by convert (hfib_all (t 0) (t 1) b (t 4)).2.2.1 using 1; ext a; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ],
        fun a => by convert (hfib_all (t 0) (t 1) a (t 4)).2.2.2.1 using 1; ext b; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]⟩
    · exact ⟨fun b => by convert (hfib_all (t 0) (t 1) (t 2) b).2.2.2.1 using 1; ext a; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ],
        fun a => by convert (hfib_all (t 0) (t 1) (t 2) a).2.2.2.2 using 1; ext b; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]⟩
    · simp at hi
  have hres_ff4 : IsFF1DOpenQ h_res 4 := isFF1DOpenQ_mono (by decide) hres_ff5
  obtain ⟨hS, _, _, hlift, hiffO, _⟩ :=
    restrict_to_subspace h_res S2 hdimS2 (by rw [hker_res]; exact inf_le_right)
  have hS_ff4 : IsFF1DOpen hS 4 := (isFF1DOpenQ_two_iff hS 4).mp ((hiffO 4 (by decide)).mpr hres_ff4)
  have hS_all := cutoff_1d_open_upper hS hS_ff4
  intro L
  exact isFF1DOpenQ_of_opKerQ_le (by rw [hker_res]; exact inf_le_left)
    (hlift L ((isFF1DOpenQ_two_iff hS L).mpr (hS_all L)))

/-- **Periodic-5 Dim-≤2 Branch Closure**:
    For any qutrit `h` with `IsFF1DPeriodicQ h 5`, if `dim G_3(h) ≤ 2` or `dim G_4(h) ≤ 2`,
    then `∀ M, IsFF1DOpenQ h M`! -/
theorem per5_dim_le_two_branch_ff (h : TwoQuditOp 3) (hper5 : IsFF1DPeriodicQ h 5)
    (hbr : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 2 ∨
           Module.finrank ℂ (GroundSpace1DOpenQ h 4) ≤ 2) :
    ∀ M : ℕ, IsFF1DOpenQ h M := by
  have h5 : IsFF1DOpenQ h 5 := isFF1DOpenQ_of_isFF1DPeriodicQ_c h hper5
  have h4 : IsFF1DOpenQ h 4 := isFF1DOpenQ_mono (by decide) h5
  have hpos3 : 0 < Module.finrank ℂ (GroundSpace1DOpenQ h 3) :=
    (isFF1DOpenQ_iff_finrank_pos h 3).mp (isFF1DOpenQ_mono (by decide) h5)
  have hpos4 : 0 < Module.finrank ℂ (GroundSpace1DOpenQ h 4) :=
    (isFF1DOpenQ_iff_finrank_pos h 4).mp h4
  have hpos5 : 0 < Module.finrank ℂ (GroundSpace1DOpenQ h 5) :=
    (isFF1DOpenQ_iff_finrank_pos h 5).mp h5
  by_cases h3_1 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 1
  · exact (dim_groundSpace_eq_one_plateau_ff (by decide) h h3_1 h4).1
  · by_cases h4_1 : Module.finrank ℂ (GroundSpace1DOpenQ h 4) = 1
    · exact (dim_groundSpace_eq_one_plateau_ff (by decide) h h4_1 h5).1
    · rcases hbr with h3 | h4'
      · exact (dim_groundSpace_eq_two_two_step_plateau (L := 3) (by decide) h (by omega)
          (by show 2 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 4); omega)).2
      · by_cases h5_1 : Module.finrank ℂ (GroundSpace1DOpenQ h 5) = 1
        · exact qutrit_g4_two_g5_one_per5_ff h (by omega) h5_1 hper5
        · exact (dim_groundSpace_eq_two_two_step_plateau (L := 4) (by decide) h (by omega)
            (by show 2 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 5); omega)).2

/-- Kernel extraction at `A_2 → A_3` when `dim K = 4, dim G_3 = 3` and `algMulL 3 z` is injective:
    forces `dim sliceSpanL3 h ≤ 3`! -/
private lemma sliceSpanL3_dim_le_three_of_algMulL3_inj (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 4)
    (hdim3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 3)
    (hL_inj : ∃ z : Qudit 3, Function.Injective (algMulL (rowSpaceQ h) 3 z)) :
    Module.finrank ℂ (sliceSpanL3 h) ≤ 3 := by
  classical
  rcases hL_inj with ⟨z, hz_inj⟩
  let R := rowSpaceQ h
  have hdimA2 : Module.finrank ℂ (QuadAlg R 2) = 4 := by
    rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg, finrank_groundSpace1DOpenQ_two_eq_opKerQ]
    exact hdimK
  have hdimA3 : Module.finrank ℂ (QuadAlg R (2 + 1)) = 3 := by
    rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]; exact hdim3
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker (algMulL R 2 z)) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (algMulL R 2 z)
    have hle : Module.finrank ℂ (LinearMap.range (algMulL R 2 z)) ≤ 3 :=
      (Submodule.finrank_le _).trans hdimA3.le
    omega
  have hker_ne : LinearMap.ker (algMulL R 2 z) ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hker_pos; omega
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hu_right : ∀ y : Qudit 3, algMulR R 2 y u = 0 := by
    intro y; apply hz_inj
    rw [map_zero, algMul_assoc_all R z y u]
    have hzu : algMulL R 2 z u = 0 := hu_mem
    rw [hzu, map_zero]
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R 2) u
  have hv_nmem : v ∉ QuadIdeal R 2 := fun hm => hu_ne ((Submodule.Quotient.mk_eq_zero _).mpr hm)
  let v2 : TwoQudit 3 := fun p => v ![p.1, p.2]
  let evalV : opKerQ h →ₗ[ℂ] ℂ :=
    { toFun := fun M => v2 ⬝ᵥ M.val
      map_add' := fun _ _ => by simp [dotProduct_add]
      map_smul' := fun _ _ => by simp [dotProduct_smul] }
  have heval_ne : evalV ≠ 0 := by
    obtain ⟨Φ, hΦ, hdot⟩ := exists_groundState_dot_ne_zero h hv_nmem
    let M : TwoQudit 3 := fun p => Φ ![p.1, p.2]
    have hM_mem : M ∈ opKerQ h := by
      have hsat := ((applyTwoSiteQ_eq_zero_iff h (by decide : (0 : Fin 2) ≠ ⟨1, by decide⟩) Φ).mp
        (hΦ 0 (by decide))) (fun _ => 0)
      convert hsat using 1; ext ⟨a, b⟩; simp only [sliceQ, M]; congr 1; funext i; fin_cases i <;> simp [setTwoQ]
    have hdot_eq : v2 ⬝ᵥ M = v ⬝ᵥ Φ := by
      let e2 : (Fin 3 × Fin 3) ≃ (Fin 2 → Fin 3) :=
        { toFun := fun p => ![p.1, p.2], invFun := fun s => (s 0, s 1),
          left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun s => by funext i; fin_cases i <;> rfl }
      exact Fintype.sum_equiv e2 _ _ fun _ => rfl
    intro h0; exact hdot (by rw [← hdot_eq]; exact congr_arg (fun g : opKerQ h →ₗ[ℂ] ℂ => g ⟨M, hM_mem⟩) h0)
  have hdim_kerV : Module.finrank ℂ (LinearMap.ker evalV) = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker evalV
    rw [hdimK] at hrn
    have hpos : 0 < Module.finrank ℂ (LinearMap.range evalV) := by
      rw [Module.finrank_pos_iff]
      have hex : ∃ M, evalV M ≠ 0 := by by_contra hall; push Not at hall; exact heval_ne (LinearMap.ext hall)
      rcases hex with ⟨M, hM⟩; exact ⟨⟨⟨evalV M, M, rfl⟩, 0, fun e => hM (congr_arg Subtype.val e)⟩⟩
    have hle1 : Module.finrank ℂ (LinearMap.range evalV) ≤ 1 := (Submodule.finrank_le _).trans (by simp)
    omega
  let K' : Submodule ℂ (TwoQudit 3) := (LinearMap.ker evalV).map (opKerQ h).subtype
  have hK'_dim : Module.finrank ℂ K' = 3 :=
    (Submodule.equivMapOfInjective (opKerQ h).subtype Subtype.val_injective _).finrank_eq.symm.trans hdim_kerV
  have hle : sliceSpanL3 h ≤ K' := by
    rw [sliceSpanL3, Submodule.span_le]
    rintro _ ⟨Φ, hΦ, c, rfl⟩
    have hmemK : (fun p : Fin 3 × Fin 3 => Φ ![p.1, p.2, c]) ∈ opKerQ h := by
      have hsat := (applyTwoSiteQ_eq_zero_iff h (by decide : (0 : Fin 3) ≠ ⟨1, by decide⟩) Φ).mp
        (hΦ 0 (by decide)) ![c, c, c]
      convert hsat using 1; ext ⟨a, b⟩; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
    refine ⟨⟨_, hmemK⟩, ?_, rfl⟩
    change v2 ⬝ᵥ (fun p : Fin 3 × Fin 3 => Φ ![p.1, p.2, c]) = 0
    have hmul_ideal : mulRQ (Pi.single c 1) v ∈ QuadIdeal R 3 :=
      (Submodule.Quotient.mk_eq_zero _).mp (hu_right (Pi.single c 1))
    have hdot0 := dotProduct_eq_zero_of_mem_quadIdeal h hmul_ideal hΦ
    have heq : mulRQ (Pi.single c 1) v ⬝ᵥ Φ = v2 ⬝ᵥ (fun p : Fin 3 × Fin 3 => Φ ![p.1, p.2, c]) := by
      let e3 : ((Fin 3 × Fin 3) × Fin 3) ≃ (Fin 3 → Fin 3) :=
        { toFun := fun ⟨⟨a, b⟩, e⟩ => ![a, b, e], invFun := fun s => ((s 0, s 1), s 2),
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun s => by funext i; fin_cases i <;> rfl }
      rw [dotProduct, dotProduct, ← Fintype.sum_equiv e3 _ _ (fun _ => rfl), Fintype.sum_prod_type]
      rw [Finset.sum_comm, Finset.sum_eq_single c]
      · refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
        have hinit : Fin.init ![a, b, c] = ![a, b] := by funext i; fin_cases i <;> rfl
        simp only [e3, Equiv.coe_fn_mk, mulRQ, LinearMap.coe_mk, AddHom.coe_mk, v2, hinit]; simp
      · intro e _ he; refine Finset.sum_eq_zero fun ⟨a, b⟩ _ => by simp [e3, mulRQ, Pi.single_apply, he]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rwa [← heq]
  exact (Submodule.finrank_mono hle).trans hK'_dim.le

/-- Helper: `algMulR 3 z` injective on `h` iff `algMulL 3 z` injective on `revOp h`. -/
private lemma algMulL_revOp_inj_of_algMulR_inj (h : TwoQuditOp 3) {z : Qudit 3}
    (hz_inj : Function.Injective (algMulR (rowSpaceQ h) 3 z)) :
    Function.Injective (algMulL (rowSpaceQ (revOp h)) 3 z) := by
  have hsurj := contractLast_surjective_of_algMulR_inj h hz_inj
  rw [injective_iff_map_eq_zero]; intro u hu
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal (rowSpaceQ (revOp h)) 3) u
  rw [algMulL_mkQ] at hu
  change Submodule.Quotient.mk (p := QuadIdeal (rowSpaceQ (revOp h)) 4) (mulLQ z v) = 0 at hu
  rw [Submodule.Quotient.mk_eq_zero] at hu
  change Submodule.Quotient.mk (p := QuadIdeal (rowSpaceQ (revOp h)) 3) v = 0
  rw [Submodule.Quotient.mk_eq_zero]
  by_contra hnm
  obtain ⟨Φ, hΦ, hdot⟩ := exists_groundState_dot_ne_zero (revOp h) hnm
  have hrr : revOp (revOp h) = h := by ext ⟨a, b⟩ ⟨c, e⟩; simp [revOp]
  have hΦ_rev : (fun s : Fin 3 → Fin 3 => Φ (fun i => s i.rev)) ∈ GroundSpace1DOpenQ h 3 := by
    have := rev_mem_gs_c hΦ; rwa [hrr] at this
  obtain ⟨Ψ, hΨ, hΨ_eq⟩ := hsurj _ hΦ_rev
  have hΨ_rev : (fun s : Fin 4 → Fin 3 => Ψ (fun i => s i.rev)) ∈ GroundSpace1DOpenQ (revOp h) 4 :=
    rev_mem_gs_c hΨ
  have hzero := dotProduct_eq_zero_of_mem_quadIdeal (revOp h) hu hΨ_rev
  apply hdot
  rw [← hzero]
  simp only [dotProduct, mulLQ]
  let e : (Fin 4 → Fin 3) ≃ Fin 3 × (Fin 3 → Fin 3) :=
    { toFun := fun s => (s 0, Fin.tail s), invFun := fun p => Fin.cons p.1 p.2,
      left_inv := fun s => Fin.cons_self_tail s, right_inv := fun p => by ext <;> simp }
  rw [Fintype.sum_equiv e _ (fun p => z p.1 * v p.2 * Ψ (fun i => Fin.cons (α := fun _ => Fin 3) p.1 p.2 i.rev))
    (fun s => by simp [e])]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 := hΨ_eq (fun i => s i.rev)
  have hrev_s : (fun i : Fin 3 => (fun j : Fin 3 => s j.rev) i.rev) = s := by funext i; simp
  rw [hrev_s] at h1
  rw [← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hidx : (fun i : Fin 4 => Fin.cons (α := fun _ => Fin 3) a s i.rev) =
      Fin.snoc (α := fun _ => Fin 3) (fun i : Fin 3 => s i.rev) a := by
    funext i; fin_cases i <;> rfl
  rw [hidx]; ring

/-- Unified Non-`so₃` Closure for BOTH `IsFF1DOpenQ h 6` and `IsFF1DPeriodicQ h 5`! -/
theorem qutrit_dimK_four_g3_three_non_so3_ff_or_per5 (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 4)
    (hdim3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 3)
    (hdim4 : Module.finrank ℂ (GroundSpace1DOpenQ h 4) = 3)
    (hff : IsFF1DOpenQ h 6 ∨ IsFF1DPeriodicQ h 5)
    (hL_dich : (∃ z : Qudit 3, Function.Injective (algMulL (rowSpaceQ h) 3 z)) ∨
      (∃ W_L : Submodule ℂ (QState 3 (Fin 3)), W_L ≤ GroundSpace1DOpenQ h 3 ∧
        Module.finrank ℂ W_L ≤ 2 ∧
        ∀ Ψ ∈ GroundSpace1DOpenQ h 4, ∀ a : Fin 3, (fun t : Fin 3 → Fin 3 => Ψ (Fin.cons a t)) ∈ W_L))
    (hR_dich : (∃ z : Qudit 3, Function.Injective (algMulR (rowSpaceQ h) 3 z)) ∨
      (∃ W_R : Submodule ℂ (QState 3 (Fin 3)), W_R ≤ GroundSpace1DOpenQ h 3 ∧
        Module.finrank ℂ W_R ≤ 2 ∧
        ∀ Ψ ∈ GroundSpace1DOpenQ h 4, ∀ c : Fin 3, (fun t : Fin 3 → Fin 3 => Ψ (Fin.snoc t c)) ∈ W_R)) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  have h5 : IsFF1DOpenQ h 5 := by
    rcases hff with h6 | hper5
    · exact isFF1DOpenQ_mono (by decide : 5 ≤ 6) h6
    · exact isFF1DOpenQ_of_isFF1DPeriodicQ_c h hper5
  rcases hL_dich with hL_inj | ⟨W_L, hWL_le, hWL_dim, hWL_mem⟩
  · rcases hR_dich with hR_inj | ⟨W_R, hWR_le, hWR_dim, hWR_mem⟩
    · have hKL : Module.finrank ℂ (sliceSpanL3 h) ≤ 3 :=
        sliceSpanL3_dim_le_three_of_algMulL3_inj h hdimK hdim3 hL_inj
      rcases hR_inj with ⟨z, hz_inj⟩
      have hR_rev : ∃ z' : Qudit 3, Function.Injective (algMulL (rowSpaceQ (revOp h)) 3 z') :=
        ⟨z, algMulL_revOp_inj_of_algMulR_inj h hz_inj⟩
      have hKL_rev : Module.finrank ℂ (sliceSpanL3 (revOp h)) ≤ 3 :=
        sliceSpanL3_dim_le_three_of_algMulL3_inj (revOp h)
          (by rw [finrank_opKerQ_revOp_c, hdimK]) (by rw [finrank_gs_revOp_c, hdim3]) hR_rev
      let swapMap : TwoQudit 3 ≃ₗ[ℂ] TwoQudit 3 :=
        { toFun := fun M p => M (p.2, p.1), invFun := fun M p => M (p.2, p.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl,
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hmap : (sliceSpanR3 h).map swapMap.toLinearMap ≤ sliceSpanL3 (revOp h) := by
        rw [sliceSpanR3, Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨Φ, hΦ, a, rfl⟩, rfl⟩
        refine Submodule.subset_span ⟨_, rev_mem_gs_c hΦ, a, ?_⟩
        ext ⟨b, c⟩
        change (fun p : Fin 3 × Fin 3 => Φ ![a, p.1, p.2]) (c, b) = Φ (fun i => ![b, c, a] i.rev)
        dsimp only; congr 1; funext k; fin_cases k <;> rfl
      have hKR : Module.finrank ℂ (sliceSpanR3 h) ≤ 3 := by
        have h1 := (Submodule.equivMapOfInjective swapMap.toLinearMap swapMap.injective
          (sliceSpanR3 h)).finrank_eq
        exact (h1.le.trans (Submodule.finrank_mono hmap)).trans hKL_rev
      exact subkernel_trap_dim3_ff h (by rw [hdim3]) hKL hKR hff
    · exact injL3_and_ckR3_imp_ff h h5 W_R hWR_le hWR_dim hWR_mem hL_inj
  · rcases hR_dich with hR_inj | ⟨W_R, hWR_le, hWR_dim, hWR_mem⟩
    · exact ckL3_and_injR3_imp_ff h h5 W_L hWL_le hWL_dim hWL_mem hR_inj
    · exact (two_sided_dim2_intersection_imp_prodState (L := 3) (by decide) h hdim3 (by rw [hdim4])
        W_L W_R hWL_le hWR_le hWL_dim hWR_dim hWL_mem hWR_mem).2

/-! ### Part 2: Bounded-Rank-2 `4 × 3` Matrix-Space Classification & Branch 3A (`g_3 = 3, g_4 ≥ 4`) -/

/-- Elementary helper: if two linear functionals `f, g : Qudit 3 →ₗ[ℂ] ℂ` satisfy
    `∀ z, f z * g z = 0`, then `f = 0 ∨ g = 0`. -/
private lemma linear_pair_prod_zero_imp {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f g : V →ₗ[ℂ] ℂ) (h : ∀ z : V, f z * g z = 0) : f = 0 ∨ g = 0 := by
  by_cases hf : f = 0
  · exact Or.inl hf
  · right; apply LinearMap.ext; intro z
    have hex : ∃ z₀ : V, f z₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hf (LinearMap.ext hall)
    rcases hex with ⟨z₀, hz₀⟩
    have hg0 : g z₀ = 0 := (mul_eq_zero.mp (h z₀)).resolve_left hz₀
    by_cases hfz : f z = 0
    · have hsum := h (z₀ + z)
      rw [map_add, map_add, hfz, add_zero, hg0, zero_add] at hsum
      exact (mul_eq_zero.mp hsum).resolve_left hz₀
    · exact (mul_eq_zero.mp (h z)).resolve_left hfz

/-- Elementary helper: if three linear functionals `f, g, k : V →ₗ[ℂ] ℂ` satisfy
    `∀ z, f z * g z * k z = 0`, then `f = 0 ∨ g = 0 ∨ k = 0`. -/
private lemma linear_triple_prod_zero_c {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f g k : V →ₗ[ℂ] ℂ) (h : ∀ z : V, f z * g z * k z = 0) : f = 0 ∨ g = 0 ∨ k = 0 := by
  by_cases hf : f = 0
  · exact Or.inl hf
  · right
    by_cases hg : g = 0
    · exact Or.inl hg
    · right
      have hex_f : ∃ z₁ : V, f z₁ ≠ 0 := by by_contra hall; push Not at hall; exact hf (LinearMap.ext hall)
      have hex_g : ∃ z₂ : V, g z₂ ≠ 0 := by by_contra hall; push Not at hall; exact hg (LinearMap.ext hall)
      rcases hex_f with ⟨z₁, hz₁⟩; rcases hex_g with ⟨z₂, hz₂⟩
      -- Find `z₀` with BOTH `f z₀ ≠ 0` and `g z₀ ≠ 0`!
      have hex_fg : ∃ z₀ : V, f z₀ ≠ 0 ∧ g z₀ ≠ 0 := by
        by_cases hg1 : g z₁ ≠ 0
        · exact ⟨z₁, hz₁, hg1⟩
        · push Not at hg1
          by_cases hf2 : f z₂ ≠ 0
          · exact ⟨z₂, hf2, hz₂⟩
          · push Not at hf2
            exact ⟨z₁ + z₂, by rw [map_add, hf2, add_zero]; exact hz₁,
              by rw [map_add, hg1, zero_add]; exact hz₂⟩
      rcases hex_fg with ⟨z₀, hf0, hg0⟩
      have hk0 : k z₀ = 0 := (mul_eq_zero.mp (h z₀)).resolve_left (mul_ne_zero hf0 hg0)
      apply LinearMap.ext; intro z
      -- Along `z₀ + t • z`: at most 2 values of `t` kill `f (z₀ + t • z)` or `g (z₀ + t • z)`,
      -- so among `t ∈ {1, 2, 3}`, some `t ≠ 0` has `f ≠ 0` and `g ≠ 0`, forcing `t * k z = 0`!
      have hbad : ∀ t : ℂ, f (z₀ + t • z) ≠ 0 → g (z₀ + t • z) ≠ 0 → t ≠ 0 → k z = 0 := by
        intro t hft hgt ht
        have h1 := (mul_eq_zero.mp (h (z₀ + t • z))).resolve_left (mul_ne_zero hft hgt)
        rw [map_add, map_smul, smul_eq_mul, hk0, zero_add] at h1
        exact (mul_eq_zero.mp h1).resolve_left ht
      have hsub : ∀ t₁ t₂ : ℂ, t₁ ≠ t₂ → f (z₀ + t₁ • z) = 0 → f (z₀ + t₂ • z) = 0 → False := by
        intro t₁ t₂ hne h1 h2
        rw [map_add, map_smul, smul_eq_mul] at h1 h2
        have hdiff : (t₁ - t₂) * f z = 0 := by linear_combination h1 - h2
        have hfz : f z = 0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
        rw [hfz, mul_zero, add_zero] at h1; exact hf0 h1
      have hsubg : ∀ t₁ t₂ : ℂ, t₁ ≠ t₂ → g (z₀ + t₁ • z) = 0 → g (z₀ + t₂ • z) = 0 → False := by
        intro t₁ t₂ hne h1 h2
        rw [map_add, map_smul, smul_eq_mul] at h1 h2
        have hdiff : (t₁ - t₂) * g z = 0 := by linear_combination h1 - h2
        have hgz : g z = 0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
        rw [hgz, mul_zero, add_zero] at h1; exact hg0 h1
      by_cases hf1 : f (z₀ + (1 : ℂ) • z) = 0
      · have hf2 : f (z₀ + (2 : ℂ) • z) ≠ 0 := fun h2 => hsub 1 2 (by norm_num) hf1 h2
        have hf3 : f (z₀ + (3 : ℂ) • z) ≠ 0 := fun h3 => hsub 1 3 (by norm_num) hf1 h3
        by_cases hg2 : g (z₀ + (2 : ℂ) • z) = 0
        · have hg3 : g (z₀ + (3 : ℂ) • z) ≠ 0 := fun h3 => hsubg 2 3 (by norm_num) hg2 h3
          exact hbad 3 hf3 hg3 (by norm_num)
        · exact hbad 2 hf2 hg2 (by norm_num)
      · by_cases hg1 : g (z₀ + (1 : ℂ) • z) = 0
        · have hg2 : g (z₀ + (2 : ℂ) • z) ≠ 0 := fun h2 => hsubg 1 2 (by norm_num) hg1 h2
          have hg3 : g (z₀ + (3 : ℂ) • z) ≠ 0 := fun h3 => hsubg 1 3 (by norm_num) hg1 h3
          by_cases hf2 : f (z₀ + (2 : ℂ) • z) = 0
          · have hf3 : f (z₀ + (3 : ℂ) • z) ≠ 0 := fun h3 => hsub 2 3 (by norm_num) hf2 h3
            exact hbad 3 hf3 hg3 (by norm_num)
          · exact hbad 2 hf2 hg2 (by norm_num)
        · exact hbad 1 hf1 hg1 one_ne_zero

/-- Common right kernel lemma for a linear family of singular `2 × 2` matrices whose column span is `⊤`. -/
private lemma common_ker_mat2_c {d : ℕ} (Q : Qudit d →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hdet : ∀ z : Qudit d, (Q z).det = 0)
    (hfull : (⨆ z : Qudit d, LinearMap.range (Q z).mulVecLin) = ⊤) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ z : Qudit d, Q z *ᵥ v = 0 := by
  classical
  have hnot_inj : ∀ z : Qudit d, ¬ Function.Injective (Q z).mulVecLin := fun z hinj => by
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hdet z)
    exact hv_ne (hinj (by simpa using hv0))
  have hex1 : ∃ z₁ : Qudit d, Q z₁ ≠ 0 := by
    by_contra hall; push Not at hall
    have hbot : (⨆ z : Qudit d, LinearMap.range (Q z).mulVecLin) = ⊥ := by
      rw [eq_bot_iff]; exact iSup_le fun z => by rw [hall z, Matrix.mulVecLin_zero, LinearMap.range_zero]
    rw [hbot] at hfull
    have : Module.finrank ℂ (Fin 2 → ℂ) = 0 := by
      rw [← finrank_top, ← hfull, finrank_bot]
    simp at this
  rcases hex1 with ⟨z₁, hz₁⟩
  obtain ⟨u₀, hu₀_ne, hu₀_0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hdet z₁)
  have hexv : ∃ v : Fin 2 → ℂ, Q z₁ *ᵥ v ≠ 0 := by
    by_contra hall; push Not at hall; apply hz₁; ext i j
    have := congr_fun (hall (Pi.single j 1)) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  rcases hexv with ⟨v, hv⟩
  have hli_uv : LinearIndependent ℂ ![u₀, v] := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
    have h1 := congr_arg (Q z₁ *ᵥ ·) hg
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, hu₀_0, smul_zero, zero_add] at h1
    have hg1 : g 1 = 0 := (smul_eq_zero.mp h1).resolve_right hv
    rw [hg1, zero_smul, add_zero] at hg
    have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hu₀_ne
    intro i; fin_cases i; exact hg0; exact hg1
  have hspan_uv : ∀ x : Fin 2 → ℂ, ∃ α β : ℂ, x = α • u₀ + β • v := by
    intro x
    let B := basisOfLinearIndependentOfCardEqFinrank hli_uv (by simp)
    refine ⟨B.repr x 0, B.repr x 1, ?_⟩
    have h := (B.sum_repr x).symm; rw [Fin.sum_univ_two] at h; simpa [B] using h
  have hkill_indep : ∀ z : Qudit d, ¬ (LinearMap.range (Q z).mulVecLin ≤ LinearMap.range (Q z₁).mulVecLin) →
      Q z *ᵥ u₀ = 0 := by
    intro z hnotle; by_contra hne0
    have hnotmem : Q z *ᵥ u₀ ∉ LinearMap.range (Q z₁).mulVecLin := by
      intro hmem
      have hex_w : ∃ x, Q z *ᵥ x ∉ LinearMap.range (Q z₁).mulVecLin := by
        by_contra hall; push Not at hall; apply hnotle; rintro _ ⟨x, rfl⟩; exact hall x
      rcases hex_w with ⟨x, hx⟩
      obtain ⟨α, β, rfl⟩ := hspan_uv x
      have hqv_nmem : Q z *ᵥ v ∉ LinearMap.range (Q z₁).mulVecLin := by
        intro hv_mem; apply hx; rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hmem) (Submodule.smul_mem _ _ hv_mem)
      obtain ⟨y, hy_ne, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hdet z)
      obtain ⟨a, b, rfl⟩ := hspan_uv y
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at hy0
      have hb0 : b = 0 := by
        by_contra hb
        have heq : Q z *ᵥ v = (-(b⁻¹ * a)) • (Q z *ᵥ u₀) := by
          have h1 : b • (Q z *ᵥ v) = (-a) • (Q z *ᵥ u₀) := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hy0
          have h2 := congr_arg (b⁻¹ • ·) h1
          simp only [smul_smul, inv_mul_cancel₀ hb, one_smul] at h2; rw [h2]; congr 1; ring
        exact hqv_nmem (heq ▸ Submodule.smul_mem _ _ hmem)
      subst hb0; simp only [zero_smul, add_zero] at hy0 hy_ne
      have ha0 : a = 0 := (smul_eq_zero.mp hy0).resolve_right hne0
      exact hy_ne (by rw [ha0, zero_smul])
    obtain ⟨u₂, hu₂_ne, hu₂_0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hdet z)
    obtain ⟨α₂, β₂, hu₂_eq⟩ := hspan_uv u₂
    have hβ₂ : β₂ ≠ 0 := by
      intro h0; subst h0; rw [zero_smul, add_zero] at hu₂_eq
      rw [hu₂_eq, Matrix.mulVec_smul] at hu₂_0
      have hα₂ : α₂ = 0 := (smul_eq_zero.mp hu₂_0).resolve_right hne0
      exact hu₂_ne (by rw [hu₂_eq, hα₂, zero_smul])
    have hqv : Q z *ᵥ v = (-(β₂⁻¹ * α₂)) • (Q z *ᵥ u₀) := by
      rw [hu₂_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at hu₂_0
      have h1 : β₂ • (Q z *ᵥ v) = (-α₂) • (Q z *ᵥ u₀) := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hu₂_0
      have h2 := congr_arg (β₂⁻¹ • ·) h1
      simp only [smul_smul, inv_mul_cancel₀ hβ₂, one_smul] at h2; rw [h2]; congr 1; ring
    obtain ⟨y, hy_ne, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hdet (z₁ + z))
    obtain ⟨a, b, rfl⟩ := hspan_uv y
    rw [map_add, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hu₀_0, smul_zero, zero_add, hqv, smul_smul] at hy0
    have hcoeff_u : a + b * (-(β₂⁻¹ * α₂)) = 0 := by
      by_contra hc
      have hmem : Q z *ᵥ u₀ ∈ LinearMap.range (Q z₁).mulVecLin := by
        have h1 : (a + b * -(β₂⁻¹ * α₂)) • (Q z *ᵥ u₀) = (-b) • (Q z₁ *ᵥ v) := by
          have : b • (Q z₁ *ᵥ v) + (a + b * -(β₂⁻¹ * α₂)) • (Q z *ᵥ u₀) = 0 := by
            rw [← hy0]; module
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right this
        have h2 := congr_arg ((a + b * -(β₂⁻¹ * α₂))⁻¹ • ·) h1
        simp only [smul_smul, inv_mul_cancel₀ hc, one_smul] at h2
        rw [h2]; exact ⟨((a + b * -(β₂⁻¹ * α₂))⁻¹ * -b) • v,
          by simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul]⟩
      exact hnotmem hmem
    have hb0 : b = 0 := by
      have h1 : b • (Q z₁ *ᵥ v) = 0 := by
        have h2 : b • (Q z₁ *ᵥ v) + (a + b * -(β₂⁻¹ * α₂)) • (Q z *ᵥ u₀) = 0 := by rw [← hy0]; module
        rwa [hcoeff_u, zero_smul, add_zero] at h2
      exact (smul_eq_zero.mp h1).resolve_right hv
    have ha0 : a = 0 := by rw [hb0, zero_mul, add_zero] at hcoeff_u; exact hcoeff_u
    exact hy_ne (by rw [ha0, hb0, zero_smul, zero_smul, add_zero])
  have hdim_r1 : Module.finrank ℂ (LinearMap.range (Q z₁).mulVecLin) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (Q z₁).mulVecLin
    have h2 : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by simp
    rw [h2] at hrn
    have hk_pos : 0 < Module.finrank ℂ (LinearMap.ker (Q z₁).mulVecLin) := by
      rw [Module.finrank_pos_iff]; exact ⟨⟨⟨u₀, hu₀_0⟩, 0, fun e => hu₀_ne (congr_arg Subtype.val e)⟩⟩
    have hr_pos : 0 < Module.finrank ℂ (LinearMap.range (Q z₁).mulVecLin) := by
      rw [Module.finrank_pos_iff]; exact ⟨⟨⟨Q z₁ *ᵥ v, v, rfl⟩, 0, fun e => hv (congr_arg Subtype.val e)⟩⟩
    omega
  have hex2 : ∃ z₂ : Qudit d, ¬ (LinearMap.range (Q z₂).mulVecLin ≤ LinearMap.range (Q z₁).mulVecLin) := by
    by_contra hall; push Not at hall
    have hfin := Submodule.finrank_mono (iSup_le hall)
    rw [hfull, finrank_top, hdim_r1] at hfin; simp at hfin
  rcases hex2 with ⟨z₂, hz₂⟩
  have hu₀_z₂ : Q z₂ *ᵥ u₀ = 0 := hkill_indep z₂ hz₂
  refine ⟨u₀, hu₀_ne, fun z => ?_⟩
  by_cases hle : LinearMap.range (Q z).mulVecLin ≤ LinearMap.range (Q z₁).mulVecLin
  · have hnotle2 : ¬ (LinearMap.range (Q (z + z₂)).mulVecLin ≤ LinearMap.range (Q z₁).mulVecLin) := by
      intro hsub; apply hz₂; rintro _ ⟨x, rfl⟩
      have h3 := Submodule.sub_mem _ (hsub ⟨x, rfl⟩) (hle ⟨x, rfl⟩)
      simpa [map_add, Matrix.add_mulVec] using h3
    have h0 := hkill_indep (z + z₂) hnotle2
    rw [map_add, Matrix.add_mulVec, hu₀_z₂, add_zero] at h0; exact h0
  · exact hkill_indep z hle

/-- Helper: any `4 × 3` matrix with column-space dimension `≤ 2` has every `3 × 3` submatrix singular. -/
private lemma submatrix_det_eq_zero_of_rank_le_two (A : Matrix (Fin 4) (Fin 3) ℂ)
    (hrk : Module.finrank ℂ (LinearMap.range A.mulVecLin) ≤ 2) (r : Fin 3 → Fin 4) :
    (A.submatrix r id).det = 0 := by
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker A.mulVecLin) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have h3 : Module.finrank ℂ (Fin 3 → ℂ) = 3 := by simp
    rw [h3] at hrn; omega
  have hker_ne : LinearMap.ker A.mulVecLin ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hker_pos; omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v, hv_ne, ?_⟩
  ext i
  have hi := congr_fun hv_mem (r i)
  simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using hi

private lemma bounded_rank2_mat43_step3
    (N' : Qudit 3 →ₗ[ℂ] Matrix (Fin 4) (Fin 3) ℂ)
    (hN'_rk : ∀ z : Qudit 3, Module.finrank ℂ (LinearMap.range (N' z).mulVecLin) ≤ 2)
    (hN'_col2_ne : ∃ z : Qudit 3, N' z *ᵥ Pi.single 2 1 ≠ 0)
    (hN'_21 : ∀ z : Qudit 3, N' z 2 1 = 0)
    (hN'_22 : ∀ z : Qudit 3, N' z 2 2 = 0)
    (hN'_32 : ∀ z : Qudit 3, N' z 3 2 = 0)
    (hN'_prod2 : ∀ z : Qudit 3, N' z 2 0 * N' z 0 2 = 0)
    (hN'_20_ne : ∃ z : Qudit 3, N' z 2 0 ≠ 0) :
    ∀ z : Qudit 3, N' z 0 2 = 0 ∧ N' z 0 1 = 0 := by
  let f20 : Qudit 3 →ₗ[ℂ] ℂ :=
    { toFun := fun z => N' z 2 0, map_add' := fun _ _ => by simp [map_add], map_smul' := fun _ _ => by simp [map_smul] }
  let f02 : Qudit 3 →ₗ[ℂ] ℂ :=
    { toFun := fun z => N' z 0 2, map_add' := fun _ _ => by simp [map_add], map_smul' := fun _ _ => by simp [map_smul] }
  let f12 : Qudit 3 →ₗ[ℂ] ℂ :=
    { toFun := fun z => N' z 1 2, map_add' := fun _ _ => by simp [map_add], map_smul' := fun _ _ => by simp [map_smul] }
  let f01 : Qudit 3 →ₗ[ℂ] ℂ :=
    { toFun := fun z => N' z 0 1, map_add' := fun _ _ => by simp [map_add], map_smul' := fun _ _ => by simp [map_smul] }
  have hf20_ne : f20 ≠ 0 := by
    rcases hN'_20_ne with ⟨z, hz⟩; intro h0
    have h1 := LinearMap.congr_fun h0 z; rw [LinearMap.zero_apply] at h1; exact hz h1
  have hf02_zero : f02 = 0 := (linear_pair_prod_zero_imp f20 f02 hN'_prod2).resolve_left hf20_ne
  have hN'_02 : ∀ z : Qudit 3, N' z 0 2 = 0 := fun z => by
    have h1 := LinearMap.congr_fun hf02_zero z; rw [LinearMap.zero_apply] at h1; exact h1
  have hf12_ne : f12 ≠ 0 := by
    intro h0
    rcases hN'_col2_ne with ⟨z, hz⟩
    apply hz
    ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Pi.single_apply, hN'_02 z]
    · have h1 : N' z 1 2 = 0 := by
        have h' := LinearMap.congr_fun h0 z; rw [LinearMap.zero_apply] at h'; exact h'
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, h1]
    · simp [Matrix.mulVec, dotProduct, Pi.single_apply, hN'_22 z]
    · simp [Matrix.mulVec, dotProduct, Pi.single_apply, hN'_32 z]
  have htriple : ∀ z : Qudit 3, f20 z * f12 z * f01 z = 0 := fun z => by
    have hd := submatrix_det_eq_zero_of_rank_le_two (N' z) (hN'_rk z) ![0, 1, 2]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      hN'_02 z, hN'_21 z, hN'_22 z] at hd
    change N' z 2 0 * N' z 1 2 * N' z 0 1 = 0
    linear_combination hd
  have hf01_zero : f01 = 0 := ((linear_triple_prod_zero_c f20 f12 f01 htriple).resolve_left hf20_ne).resolve_left hf12_ne
  intro z; refine ⟨hN'_02 z, ?_⟩
  have h1 := LinearMap.congr_fun hf01_zero z; rw [LinearMap.zero_apply] at h1; exact h1

private def block2_3 (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => A 0 0
    | 0, 1 => A 0 1
    | 1, 0 => A 1 0
    | 1, 1 => A 1 1
    | 2, 2 => 1
    | _, _ => 0

private lemma block2_3_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    block2_3 A * block2_3 B = block2_3 (A * B) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block2_3, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]

private lemma block2_3_one : block2_3 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [block2_3]

private def block2_4 (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => A 0 0
    | 0, 1 => A 0 1
    | 1, 0 => A 1 0
    | 1, 1 => A 1 1
    | 2, 2 => 1
    | 3, 3 => 1
    | _, _ => 0

private lemma block2_4_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    block2_4 A * block2_4 B = block2_4 (A * B) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block2_4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

private lemma block2_4_one : block2_4 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [block2_4]

private lemma bounded_rank2_mat43_step2a
    (N : Qudit 3 →ₗ[ℂ] Matrix (Fin 4) (Fin 3) ℂ) (z₀ : Qudit 3)
    (hN_z0 : N z₀ = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0], ![0, 0, 0]])
    (hN_rk : ∀ z : Qudit 3, Module.finrank ℂ (LinearMap.range (N z).mulVecLin) ≤ 2)
    (hN_no_right : ∀ v : Fin 3 → ℂ, (∀ z : Qudit 3, N z *ᵥ v = 0) → v = 0)
    (hN_full : (⨆ z : Qudit 3, LinearMap.range (N z).mulVecLin) = ⊤) :
    (∀ z : Qudit 3, N z 2 2 = 0) ∧ (∀ z : Qudit 3, N z 3 2 = 0) ∧
    (∀ z : Qudit 3, N z 2 0 * N z 0 2 + N z 2 1 * N z 1 2 = 0) ∧
    ∃ (Q2 : Qudit 3 →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
      (∀ z, Q2 z = Matrix.of ![![N z 2 0, N z 2 1], ![N z 3 0, N z 3 1]]) ∧
      (∀ z, (Q2 z).det = 0) ∧
      (⨆ z : Qudit 3, LinearMap.range (Q2 z).mulVecLin) = ⊤ := by
  classical
  have hminor : ∀ (z : Qudit 3) (t : ℂ) (r : Fin 3 → Fin 4),
      ((t • N z₀ + N z).submatrix r id).det = 0 := fun z t r => by
    have hsum : t • N z₀ + N z = N (t • z₀ + z) := by rw [map_add, map_smul]
    rw [hsum]; exact submatrix_det_eq_zero_of_rank_le_two (N (t • z₀ + z)) (hN_rk _) r
  have hNz0_val : ∀ (i : Fin 4) (j : Fin 3), N z₀ i j = if i.val = j.val ∧ i.val < 2 then 1 else 0 := fun i j => by
    rw [hN_z0]; fin_cases i <;> fin_cases j <;> rfl
  have hdet3 : ∀ (A : Matrix (Fin 4) (Fin 3) ℂ) (a b c : Fin 4),
      (A.submatrix ![a, b, c] id).det =
        A a 0 * A b 1 * A c 2 + A a 1 * A b 2 * A c 0 + A a 2 * A b 0 * A c 1 -
        A a 0 * A b 2 * A c 1 - A a 1 * A b 0 * A c 2 - A a 2 * A b 1 * A c 0 := fun A a b c => by
    have h0 : ![a, b, c] 0 = a := rfl
    have h1 : ![a, b, c] 1 = b := rfl
    have h2 : ![a, b, c] 2 = c := rfl
    rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, id_eq, h0, h1, h2]
    ring
  have hw2 : ∀ z : Qudit 3, N z 2 2 = 0 := fun z => by
    have h0 := hminor z 0 ![0, 1, 2]; have h1 := hminor z 1 ![0, 1, 2]; have hm1 := hminor z (-1) ![0, 1, 2]
    rw [hdet3] at h0 h1 hm1
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hNz0_val] at h0 h1 hm1
    norm_num at h0 h1 hm1
    have h2 : (2 : ℂ) * N z 2 2 = 0 := by linear_combination h1 + hm1 - 2 * h0
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hw3 : ∀ z : Qudit 3, N z 3 2 = 0 := fun z => by
    have h0 := hminor z 0 ![0, 1, 3]; have h1 := hminor z 1 ![0, 1, 3]; have hm1 := hminor z (-1) ![0, 1, 3]
    rw [hdet3] at h0 h1 hm1
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hNz0_val] at h0 h1 hm1
    norm_num at h0 h1 hm1
    have h2 : (2 : ℂ) * N z 3 2 = 0 := by linear_combination h1 + hm1 - 2 * h0
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hQu2 : ∀ z : Qudit 3, N z 2 0 * N z 0 2 + N z 2 1 * N z 1 2 = 0 := fun z => by
    have h1 := hminor z 1 ![0, 1, 2]; have hm1 := hminor z (-1) ![0, 1, 2]
    rw [hdet3] at h1 hm1
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hNz0_val, hw2 z] at h1 hm1
    norm_num at h1 hm1
    have h2 : (2 : ℂ) * (N z 2 0 * N z 0 2 + N z 2 1 * N z 1 2) = 0 := by linear_combination -(h1 - hm1)
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  let Q2 : Qudit 3 →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun z => Matrix.of ![![N z 2 0, N z 2 1], ![N z 3 0, N z 3 1]]
      map_add' := fun z₁ z₂ => by ext i j; fin_cases i <;> fin_cases j <;> simp [map_add]
      map_smul' := fun c z => by ext i j; fin_cases i <;> fin_cases j <;> simp [map_smul] }
  have hQ2_det_eq : ∀ z : Qudit 3, (Q2 z).det = N z 2 0 * N z 3 1 - N z 2 1 * N z 3 0 := fun z => by
    simp [Matrix.det_fin_two, Q2]
  have hu0_detQ : ∀ z : Qudit 3, N z 0 2 * (Q2 z).det = 0 := fun z => by
    have h0 := hminor z 0 ![0, 2, 3]
    rw [hdet3] at h0
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_mul, zero_add, hw2 z, hw3 z] at h0
    rw [hQ2_det_eq z]; linear_combination h0
  have hu1_detQ : ∀ z : Qudit 3, N z 1 2 * (Q2 z).det = 0 := fun z => by
    have h0 := hminor z 0 ![1, 2, 3]
    rw [hdet3] at h0
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_mul, zero_add, hw2 z, hw3 z] at h0
    rw [hQ2_det_eq z]; linear_combination h0
  have hex_u : ∃ z₁ : Qudit 3, N z₁ 0 2 ≠ 0 ∨ N z₁ 1 2 ≠ 0 := by
    by_contra hall; push Not at hall
    have he2 : (Pi.single 2 (1 : ℂ) : Fin 3 → ℂ) = 0 := hN_no_right _ fun z => by
      ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct, Pi.single_apply, (hall z).1]
      · simp [Matrix.mulVec, dotProduct, Pi.single_apply, (hall z).2]
      · simp [Matrix.mulVec, dotProduct, Pi.single_apply, hw2 z]
      · simp [Matrix.mulVec, dotProduct, Pi.single_apply, hw3 z]
    have := congr_fun he2 2; simp at this
  have hQ2_det : ∀ z : Qudit 3, (Q2 z).det = 0 := by
    have hquad_zero : ∀ (f : Qudit 3 →ₗ[ℂ] ℂ) (z₁ : Qudit 3), f z₁ ≠ 0 →
        (∀ z, f z * (Q2 z).det = 0) → ∀ z, (Q2 z).det = 0 := by
      intro f z₁ hf1 hmul z
      let c₀ := (Q2 z₁).det
      let c₁ := N z₁ 2 0 * N z 3 1 + N z 2 0 * N z₁ 3 1 - N z₁ 2 1 * N z 3 0 - N z 2 1 * N z₁ 3 0
      let c₂ := (Q2 z).det
      have hpoly : ∀ s : ℂ, (Q2 (z₁ + s • z)).det = c₂ * s ^ 2 + c₁ * s + c₀ := fun s => by
        simp [Matrix.det_fin_two, Q2, c₀, c₁, c₂]; ring
      have hc0 : c₀ = 0 := (mul_eq_zero.mp (hmul z₁)).resolve_left hf1
      have hkill : ∀ s : ℂ, s ≠ 0 → f (z₁ + s • z) ≠ 0 → c₂ * s + c₁ = 0 := fun s hs hfs => by
        have h0 := (mul_eq_zero.mp (hmul (z₁ + s • z))).resolve_left hfs
        rw [hpoly s, hc0, add_zero] at h0
        have hfac : s * (c₂ * s + c₁) = 0 := by linear_combination h0
        exact (mul_eq_zero.mp hfac).resolve_left hs
      have huniq : ∀ s₁ s₂ : ℂ, s₁ ≠ s₂ → f (z₁ + s₁ • z) = 0 → f (z₁ + s₂ • z) = 0 → False := fun s₁ s₂ hne h1 h2 => by
        rw [map_add, map_smul, smul_eq_mul] at h1 h2
        have hfz : f z = 0 := (mul_eq_zero.mp (show (s₁ - s₂) * f z = 0 by linear_combination h1 - h2)).resolve_left
          (sub_ne_zero.mpr hne)
        rw [hfz, mul_zero, add_zero] at h1; exact hf1 h1
      by_cases hf_1 : f (z₁ + (1 : ℂ) • z) = 0
      · have h2 := hkill 2 (by norm_num) (fun h => huniq 1 2 (by norm_num) hf_1 h)
        have h3 := hkill 3 (by norm_num) (fun h => huniq 1 3 (by norm_num) hf_1 h)
        linear_combination h3 - h2
      · by_cases hf_2 : f (z₁ + (2 : ℂ) • z) = 0
        · have h1 := hkill 1 one_ne_zero hf_1
          have h3 := hkill 3 (by norm_num) (fun h => huniq 2 3 (by norm_num) hf_2 h)
          have h2c : (2 : ℂ) * c₂ = 0 := by linear_combination h3 - h1
          exact (mul_eq_zero.mp h2c).resolve_left two_ne_zero
        · have h1 := hkill 1 one_ne_zero hf_1
          have h2 := hkill 2 (by norm_num) hf_2
          linear_combination h2 - h1
    rcases hex_u with ⟨z₁, h0 | h1⟩
    · exact hquad_zero
        { toFun := fun z => N z 0 2
          map_add' := fun _ _ => by simp [map_add]
          map_smul' := fun _ _ => by simp [map_smul] } z₁ h0 hu0_detQ
    · exact hquad_zero
        { toFun := fun z => N z 1 2
          map_add' := fun _ _ => by simp [map_add]
          map_smul' := fun _ _ => by simp [map_smul] } z₁ h1 hu1_detQ
  have hQ2_full : (⨆ z : Qudit 3, LinearMap.range (Q2 z).mulVecLin) = ⊤ := by
    rw [eq_top_iff]; intro y _
    let w : Fin 4 → ℂ := ![0, 0, y 0, y 1]
    have hw : w ∈ ⨆ z : Qudit 3, LinearMap.range (N z).mulVecLin := by rw [hN_full]; trivial
    let proj23 : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun v => ![v 2, v 3]
        map_add' := fun _ _ => by ext i; fin_cases i <;> simp
        map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
    have hmap := Submodule.mem_map_of_mem (f := proj23) hw
    rw [Submodule.map_iSup] at hmap
    have hy_eq : proj23 w = y := by ext i; fin_cases i <;> simp [proj23, w]
    rw [hy_eq] at hmap
    have hle : (⨆ z : Qudit 3, (LinearMap.range (N z).mulVecLin).map proj23) ≤
        ⨆ z : Qudit 3, LinearMap.range (Q2 z).mulVecLin := by
      refine iSup_le fun z => ?_
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      refine Submodule.mem_iSup_of_mem z ⟨![x 0, x 1], ?_⟩
      ext i; fin_cases i <;>
        simp [proj23, Q2, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, hw2 z, hw3 z]
    exact hle hmap
  exact ⟨hw2, hw3, hQu2, Q2, fun _ => rfl, hQ2_det, hQ2_full⟩

private lemma exists_col_basis_mat2 (v₀ : Fin 2 → ℂ) (hv₀_ne : v₀ ≠ 0) :
    ∃ (w₀ : Fin 2 → ℂ) (S2 S2inv : Matrix (Fin 2) (Fin 2) ℂ),
      S2 0 0 = w₀ 0 ∧ S2 0 1 = v₀ 0 ∧ S2 1 0 = w₀ 1 ∧ S2 1 1 = v₀ 1 ∧
      S2 * S2inv = 1 ∧ S2inv * S2 = 1 := by
  have hex_w₀ : ∃ w₀ : Fin 2 → ℂ, LinearIndependent ℂ ![w₀, v₀] := by
    by_cases h0 : v₀ 0 ≠ 0
    · refine ⟨![0, 1], ?_⟩
      rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
      have h0' := congr_fun hg 0; have h1' := congr_fun hg 1
      simp at h0' h1'
      have hg1 : g 1 = 0 := h0'.resolve_right h0
      rw [hg1, zero_mul, add_zero] at h1'
      intro i; fin_cases i; exact h1'; exact hg1
    · push Not at h0
      have h1 : v₀ 1 ≠ 0 := fun h1 => hv₀_ne (by ext i; fin_cases i; exact h0; exact h1)
      refine ⟨![1, 0], ?_⟩
      rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
      have h0' := congr_fun hg 0; have h1' := congr_fun hg 1
      simp [h0] at h0' h1'
      have hg1 : g 1 = 0 := h1'.resolve_right h1
      intro i; fin_cases i; exact h0'; exact hg1
  rcases hex_w₀ with ⟨w₀, hw₀_li⟩
  let S2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![w₀ 0, v₀ 0], ![w₀ 1, v₀ 1]]
  have hS2_unit : IsUnit S2.det := by
    rw [isUnit_iff_ne_zero]; intro hd0
    obtain ⟨g, hg_ne, hg0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0
    have hsum : ∑ i : Fin 2, g i • ![w₀, v₀] i = 0 := by
      rw [Fin.sum_univ_two]; ext j; have hj := congr_fun hg0 j
      fin_cases j <;> simp [S2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hj ⊢ <;> linear_combination hj
    exact hg_ne (funext (Fintype.linearIndependent_iff.mp hw₀_li g hsum))
  exact ⟨w₀, S2, S2⁻¹, rfl, rfl, rfl, rfl,
    Matrix.mul_nonsing_inv _ hS2_unit, Matrix.nonsing_inv_mul _ hS2_unit⟩

private lemma bounded_rank2_mat43_pullback
    (N N' : Qudit 3 →ₗ[ℂ] Matrix (Fin 4) (Fin 3) ℂ)
    (L4 L4inv : Matrix (Fin 4) (Fin 4) ℂ) (R3 R3inv : Matrix (Fin 3) (Fin 3) ℂ)
    (hN'_def : ∀ z, N' z = L4 * N z * R3)
    (hR3_inv_mul : R3inv * R3 = 1) (hL4_inv_mul : L4inv * L4 = 1) (hL4_mul_inv : L4 * L4inv = 1)
    (hN'_01 : ∀ z, N' z 0 1 = 0) (hN'_02 : ∀ z, N' z 0 2 = 0)
    (hN'_21 : ∀ z, N' z 2 1 = 0) (hN'_22 : ∀ z, N' z 2 2 = 0)
    (hN'_31 : ∀ z, N' z 3 1 = 0) (hN'_32 : ∀ z, N' z 3 2 = 0) :
    ∃ (U : Submodule ℂ (Fin 3 → ℂ)), Module.finrank ℂ U = 2 ∧
      ∃ k₀ : Fin 4 → ℂ, k₀ ≠ 0 ∧ ∀ z : Qudit 3, ∀ u ∈ U, N z *ᵥ u ∈ Submodule.span ℂ {k₀} := by
  let v12 : Fin 2 → (Fin 3 → ℂ) :=
    ![(Pi.single (1 : Fin 3) (1 : ℂ) : Fin 3 → ℂ), (Pi.single (2 : Fin 3) (1 : ℂ) : Fin 3 → ℂ)]
  let U' : Submodule ℂ (Fin 3 → ℂ) := Submodule.span ℂ (Set.range v12)
  have hU'_dim : Module.finrank ℂ U' = 2 := by
    have hli : LinearIndependent ℂ v12 := by
      rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
      have h1 := congr_fun hg 1; have h2 := congr_fun hg 2
      simp [v12] at h1 h2; intro i; fin_cases i; exact h1; exact h2
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hR3_inj : Function.Injective R3.mulVecLin := by
    intro v₁ v₂ h1
    have h2 := congr_arg (R3inv *ᵥ ·) h1
    simpa [Matrix.mulVec_mulVec, hR3_inv_mul] using h2
  let U : Submodule ℂ (Fin 3 → ℂ) := U'.map R3.mulVecLin
  have hU_dim : Module.finrank ℂ U = 2 := by
    rw [← (Submodule.equivMapOfInjective R3.mulVecLin hR3_inj U').finrank_eq, hU'_dim]
  let k₀ : Fin 4 → ℂ := L4inv *ᵥ Pi.single 1 1
  have hk₀_ne : k₀ ≠ 0 := by
    intro h0
    have h1 := congr_arg (L4 *ᵥ ·) h0
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, hL4_mul_inv, Matrix.one_mulVec] at h1
    have := congr_fun h1 1; simp at this
  refine ⟨U, hU_dim, k₀, hk₀_ne, fun z u hu => ?_⟩
  rcases hu with ⟨u', hu', rfl⟩
  have hu'0 : u' 0 = 0 := by
    have hle : U' ≤ LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0) := by
      dsimp only [U']; rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [v12]
    exact hle hu'
  have hN'u' : N' z *ᵥ u' = (N' z 1 1 * u' 1 + N' z 1 2 * u' 2) • Pi.single 1 1 := by
    ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hu'0, hN'_01 z, hN'_02 z]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hu'0]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hu'0, hN'_21 z, hN'_22 z]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hu'0, hN'_31 z, hN'_32 z]
  rw [Submodule.mem_span_singleton]
  refine ⟨N' z 1 1 * u' 1 + N' z 1 2 * u' 2, ?_⟩
  have h1 := congr_arg (L4inv *ᵥ ·) hN'u'
  rw [Matrix.mulVec_smul] at h1
  have h2 : L4inv *ᵥ (N' z *ᵥ u') = N z *ᵥ (R3 *ᵥ u') := by
    rw [hN'_def z, Matrix.mul_assoc, Matrix.mulVec_mulVec, ← Matrix.mul_assoc L4inv,
      hL4_inv_mul, Matrix.one_mul, ← Matrix.mulVec_mulVec]
  rw [h2] at h1
  exact h1.symm

private lemma bounded_rank2_mat43_step2
    (N : Qudit 3 →ₗ[ℂ] Matrix (Fin 4) (Fin 3) ℂ) (z₀ : Qudit 3)
    (hN_z0 : N z₀ = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0], ![0, 0, 0]])
    (hN_rk : ∀ z : Qudit 3, Module.finrank ℂ (LinearMap.range (N z).mulVecLin) ≤ 2)
    (hN_no_right : ∀ v : Fin 3 → ℂ, (∀ z : Qudit 3, N z *ᵥ v = 0) → v = 0)
    (hN_full : (⨆ z : Qudit 3, LinearMap.range (N z).mulVecLin) = ⊤) :
    ∃ (U : Submodule ℂ (Fin 3 → ℂ)), Module.finrank ℂ U = 2 ∧
      ∃ k₀ : Fin 4 → ℂ, k₀ ≠ 0 ∧ ∀ z : Qudit 3, ∀ u ∈ U, N z *ᵥ u ∈ Submodule.span ℂ {k₀} := by
  classical
  obtain ⟨hw2, hw3, hQu2, Q2, hQ2_def, hQ2_det, hQ2_full⟩ :=
    bounded_rank2_mat43_step2a N z₀ hN_z0 hN_rk hN_no_right hN_full
  obtain ⟨v₀, hv₀_ne, hv₀_ker⟩ := common_ker_mat2_c Q2 hQ2_det hQ2_full
  obtain ⟨w₀, S2, S2inv, hS2_00, hS2_01, hS2_10, hS2_11, hS2_mul, hS2_inv_mul⟩ :=
    exists_col_basis_mat2 v₀ hv₀_ne
  let R3 : Matrix (Fin 3) (Fin 3) ℂ := block2_3 S2
  let R3inv : Matrix (Fin 3) (Fin 3) ℂ := block2_3 S2inv
  let L4 : Matrix (Fin 4) (Fin 4) ℂ := block2_4 S2inv
  let L4inv : Matrix (Fin 4) (Fin 4) ℂ := block2_4 S2
  have hR3_inv_mul : R3inv * R3 = 1 := by
    show block2_3 S2inv * block2_3 S2 = 1
    rw [block2_3_mul, hS2_inv_mul, block2_3_one]
  have hL4_inv_mul : L4inv * L4 = 1 := by
    show block2_4 S2 * block2_4 S2inv = 1
    rw [block2_4_mul, hS2_mul, block2_4_one]
  have hL4_mul_inv : L4 * L4inv = 1 := by
    show block2_4 S2inv * block2_4 S2 = 1
    rw [block2_4_mul, hS2_inv_mul, block2_4_one]
  let N' : Qudit 3 →ₗ[ℂ] Matrix (Fin 4) (Fin 3) ℂ :=
    { toFun := fun z => L4 * N z * R3
      map_add' := fun z₁ z₂ => by simp [map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c z => by simp [map_smul, Matrix.mul_smul, Matrix.smul_mul] }
  have hN'_entry : ∀ (z : Qudit 3) (i : Fin 4) (j : Fin 3),
      N' z i j = ∑ k : Fin 3, (∑ l : Fin 4, L4 i l * N z l k) * R3 k j := fun z i j => by
    change (L4 * N z * R3) i j = _
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_apply]
  have hL4_r2 : ∀ l : Fin 4, L4 2 l = if l = 2 then 1 else 0 := fun l => by fin_cases l <;> simp [L4, block2_4]
  have hL4_r3 : ∀ l : Fin 4, L4 3 l = if l = 3 then 1 else 0 := fun l => by fin_cases l <;> simp [L4, block2_4]
  have hL4_r0 : ∀ l : Fin 4, L4 0 l = ![S2inv 0 0, S2inv 0 1, 0, 0] l := fun l => by fin_cases l <;> simp [L4, block2_4]
  have hR3_c0 : ∀ k : Fin 3, R3 k 0 = ![w₀ 0, w₀ 1, 0] k := fun k => by fin_cases k <;> simp [R3, block2_3, hS2_00, hS2_10]
  have hR3_c1 : ∀ k : Fin 3, R3 k 1 = ![v₀ 0, v₀ 1, 0] k := fun k => by fin_cases k <;> simp [R3, block2_3, hS2_01, hS2_11]
  have hR3_c2 : ∀ k : Fin 3, R3 k 2 = if k = 2 then 1 else 0 := fun k => by fin_cases k <;> simp [R3, block2_3]
  have hN'_20_eq : ∀ z : Qudit 3, N' z 2 0 = N z 2 0 * w₀ 0 + N z 2 1 * w₀ 1 := fun z => by
    rw [hN'_entry]; simp [hL4_r2, hR3_c0, Fin.sum_univ_three]
  have hN'_02_eq : ∀ z : Qudit 3, N' z 0 2 = S2inv 0 0 * N z 0 2 + S2inv 0 1 * N z 1 2 := fun z => by
    rw [hN'_entry]; simp [hL4_r0, hR3_c2, Fin.sum_univ_four]
  have hN'_21 : ∀ z : Qudit 3, N' z 2 1 = 0 := fun z => by
    have h0 := congr_fun (hv₀_ker z) 0
    rw [hQ2_def z] at h0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    rw [hN'_entry]; simp [hL4_r2, hR3_c1, Fin.sum_univ_three]
    linear_combination h0
  have hN'_31 : ∀ z : Qudit 3, N' z 3 1 = 0 := fun z => by
    have h1 := congr_fun (hv₀_ker z) 1
    rw [hQ2_def z] at h1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
    rw [hN'_entry]; simp [hL4_r3, hR3_c1, Fin.sum_univ_three]
    linear_combination h1
  have hN'_22 : ∀ z : Qudit 3, N' z 2 2 = 0 := fun z => by
    rw [hN'_entry]; simp [hL4_r2, hR3_c2, hw2 z]
  have hN'_32 : ∀ z : Qudit 3, N' z 3 2 = 0 := fun z => by
    rw [hN'_entry]; simp [hL4_r3, hR3_c2, hw3 z]
  have hN'_prod2 : ∀ z : Qudit 3, N' z 2 0 * N' z 0 2 = 0 := fun z => by
    have h00 := congr_fun (congr_fun hS2_mul 0) 0
    have h01 := congr_fun (congr_fun hS2_mul 0) 1
    have h10 := congr_fun (congr_fun hS2_mul 1) 0
    have h11 := congr_fun (congr_fun hS2_mul 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, hS2_00, hS2_01, hS2_10, hS2_11] at h00 h01 h10 h11
    have hq2 := hQu2 z
    have hker0 := congr_fun (hv₀_ker z) 0
    rw [hQ2_def z] at hker0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hker0
    rw [hN'_20_eq z, hN'_02_eq z]
    have h2 : (N z 2 0 * w₀ 0 + N z 2 1 * w₀ 1) * (S2inv 0 0 * N z 0 2 + S2inv 0 1 * N z 1 2) +
              (N z 2 0 * v₀ 0 + N z 2 1 * v₀ 1) * (S2inv 1 0 * N z 0 2 + S2inv 1 1 * N z 1 2) =
              N z 2 0 * N z 0 2 + N z 2 1 * N z 1 2 := by
      linear_combination (N z 2 0 * N z 0 2) * h00 + (N z 2 0 * N z 1 2) * h01 +
        (N z 2 1 * N z 0 2) * h10 + (N z 2 1 * N z 1 2) * h11
    linear_combination h2 + hq2 - (S2inv 1 0 * N z 0 2 + S2inv 1 1 * N z 1 2) * hker0
  have hN'_20_ne : ∃ z : Qudit 3, N' z 2 0 ≠ 0 := by
    by_contra hall; push Not at hall
    have hmem : (![1, 0] : Fin 2 → ℂ) ∈ ⨆ z : Qudit 3, LinearMap.range (Q2 z).mulVecLin := by
      rw [hQ2_full]; trivial
    have hle : (⨆ z : Qudit 3, LinearMap.range (Q2 z).mulVecLin) ≤
        LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0) := by
      refine iSup_le fun z => ?_
      rintro _ ⟨x, rfl⟩
      show (Q2 z *ᵥ x) 0 = 0
      have h0 : N z 2 0 * w₀ 0 + N z 2 1 * w₀ 1 = 0 := by rw [← hN'_20_eq z]; exact hall z
      have h1 : N z 2 0 * v₀ 0 + N z 2 1 * v₀ 1 = 0 := by
        have hk := congr_fun (hv₀_ker z) 0; rw [hQ2_def z] at hk
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hk
      have ha : N z 2 0 = 0 := by
        have h00 := congr_fun (congr_fun hS2_mul 0) 0; have h10 := congr_fun (congr_fun hS2_mul 1) 0
        simp [Matrix.mul_apply, Fin.sum_univ_two, hS2_00, hS2_01, hS2_10, hS2_11] at h00 h10
        linear_combination S2inv 0 0 * h0 + S2inv 1 0 * h1 - N z 2 0 * h00 - N z 2 1 * h10
      have hb : N z 2 1 = 0 := by
        have h01 := congr_fun (congr_fun hS2_mul 0) 1; have h11 := congr_fun (congr_fun hS2_mul 1) 1
        simp [Matrix.mul_apply, Fin.sum_univ_two, hS2_00, hS2_01, hS2_10, hS2_11] at h01 h11
        linear_combination S2inv 0 1 * h0 + S2inv 1 1 * h1 - N z 2 0 * h01 - N z 2 1 * h11
      rw [hQ2_def z]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ha, hb]
    have h0 := hle hmem; simp at h0
  have hN'_rk : ∀ z : Qudit 3, Module.finrank ℂ (LinearMap.range (N' z).mulVecLin) ≤ 2 := fun z => by
    have hle : LinearMap.range (N' z).mulVecLin ≤ (LinearMap.range (N z).mulVecLin).map L4.mulVecLin := by
      rintro _ ⟨v, rfl⟩; refine ⟨N z *ᵥ (R3 *ᵥ v), ⟨R3 *ᵥ v, rfl⟩, ?_⟩
      change L4 *ᵥ (N z *ᵥ (R3 *ᵥ v)) = (L4 * N z * R3) *ᵥ v
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact ((Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)).trans (hN_rk z)
  have hN'_col2_ne : ∃ z : Qudit 3, N' z *ᵥ Pi.single 2 1 ≠ 0 := by
    by_contra hall; push Not at hall
    have hR3e2 : R3 *ᵥ Pi.single 2 (1 : ℂ) = 0 := hN_no_right _ fun z => by
      have h1 := congr_arg (L4inv *ᵥ ·) (hall z)
      have hN'z : N' z = L4 * (N z * R3) := Matrix.mul_assoc L4 (N z) R3
      rw [Matrix.mulVec_zero, hN'z, Matrix.mulVec_mulVec, ← Matrix.mul_assoc L4inv,
        hL4_inv_mul, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1
      exact h1
    have h2 := congr_fun hR3e2 2
    simp [R3, block2_3, Matrix.mulVec, dotProduct, Pi.single_apply] at h2
  have h02_01 := bounded_rank2_mat43_step3 N' hN'_rk hN'_col2_ne hN'_21 hN'_22 hN'_32 hN'_prod2 hN'_20_ne
  exact bounded_rank2_mat43_pullback N N' L4 L4inv R3 R3inv (fun _ => rfl)
    hR3_inv_mul hL4_inv_mul hL4_mul_inv (fun z => (h02_01 z).2) (fun z => (h02_01 z).1)
    hN'_21 hN'_22 hN'_31 hN'_32
set_option maxHeartbeats 800000 in
/-- **Bounded-Rank-2 `4 × 3` Matrix-Space Classification over `ℂ`**:
    Any linear map `M : Qudit 3 →ₗ[ℂ] Matrix (Fin 4) (Fin 3) ℂ` such that every `M z` has rank `≤ 2`,
    with no common right kernel and full 4D column span, is ALWAYS a `(2, 1)`-compression space:
    `∃ U ≤ ℂ³` of dim `2` and `k₀ ∈ ℂ⁴ \ {0}` such that `∀ z, ∀ u ∈ U, M z *ᵥ u ∈ span {k₀}`! -/
theorem bounded_rank2_mat43_compression
    (M : Qudit 3 →ₗ[ℂ] Matrix (Fin 4) (Fin 3) ℂ)
    (hrk : ∀ z : Qudit 3, Module.finrank ℂ (LinearMap.range (M z).mulVecLin) ≤ 2)
    (hno_right : ∀ v : Fin 3 → ℂ, (∀ z : Qudit 3, M z *ᵥ v = 0) → v = 0)
    (hfull_img : (⨆ z : Qudit 3, LinearMap.range (M z).mulVecLin) = ⊤) :
    ∃ U : Submodule ℂ (Fin 3 → ℂ), Module.finrank ℂ U = 2 ∧
      ∃ k₀ : Fin 4 → ℂ, k₀ ≠ 0 ∧ ∀ z : Qudit 3, ∀ u ∈ U, M z *ᵥ u ∈ Submodule.span ℂ {k₀} := by
  classical
  -- Step 0: Prove `∃ z₀, rank (M z₀) = 2` (cannot have all `rank ≤ 1`!).
  have hex_rk2 : ∃ z₀ : Qudit 3, Module.finrank ℂ (LinearMap.range (M z₀).mulVecLin) = 2 := by
    by_contra hall; push Not at hall
    have hrk1 : ∀ z : Qudit 3, Module.finrank ℂ (LinearMap.range (M z).mulVecLin) ≤ 1 := fun z => by
      have hle := hrk z; have hne := hall z; omega
    have hex0 : ∃ z₀ : Qudit 3, M z₀ ≠ 0 := by
      by_contra h0; push Not at h0
      have hbot : (⨆ z : Qudit 3, LinearMap.range (M z).mulVecLin) = ⊥ := by
        rw [eq_bot_iff]; exact iSup_le fun z => by rw [h0 z, Matrix.mulVecLin_zero, LinearMap.range_zero]
      rw [hbot] at hfull_img
      have : Module.finrank ℂ (Fin 4 → ℂ) = 0 := by rw [← finrank_top, ← hfull_img, finrank_bot]
      simp at this
    rcases hex0 with ⟨z₀, hz₀⟩
    have hex_v1 : ∃ v₁ : Fin 3 → ℂ, M z₀ *ᵥ v₁ ≠ 0 := by
      by_contra h0; push Not at h0; apply hz₀; ext i j
      have := congr_fun (h0 (Pi.single j 1)) i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
    rcases hex_v1 with ⟨v₁, hv₁⟩
    let u₀ : Fin 4 → ℂ := M z₀ *ᵥ v₁
    have hdim_r0 : Module.finrank ℂ (LinearMap.range (M z₀).mulVecLin) = 1 := by
      have hpos : 0 < Module.finrank ℂ (LinearMap.range (M z₀).mulVecLin) := by
        rw [Module.finrank_pos_iff]; exact ⟨⟨⟨u₀, v₁, rfl⟩, 0, fun e => hv₁ (congr_arg Subtype.val e)⟩⟩
      have hle := hrk1 z₀; omega
    have hspan_r0 : Submodule.span ℂ ({u₀} : Set (Fin 4 → ℂ)) = LinearMap.range (M z₀).mulVecLin := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]; rintro _ rfl; exact ⟨v₁, rfl⟩
      · rw [finrank_span_singleton hv₁, hdim_r0]
    let U0 : Submodule ℂ (Fin 3 → ℂ) := LinearMap.ker (M z₀).mulVecLin
    have hdimU0 : Module.finrank ℂ U0 = 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (M z₀).mulVecLin
      have h3 : Module.finrank ℂ (Fin 3 → ℂ) = 3 := by simp
      rw [h3, hdim_r0] at hrn; change Module.finrank ℂ (LinearMap.ker (M z₀).mulVecLin) = 2; omega
    have hkill_indep : ∀ z : Qudit 3, ¬ (LinearMap.range (M z).mulVecLin ≤ LinearMap.range (M z₀).mulVecLin) →
        ∀ u ∈ U0, M z *ᵥ u = 0 := by
      intro z hnotle u hu; by_contra hne0
      have hspan_of_rk1 : ∀ (z' : Qudit 3) (x y : Fin 3 → ℂ), M z' *ᵥ x ≠ 0 →
          M z' *ᵥ y ∈ Submodule.span ℂ ({M z' *ᵥ x} : Set (Fin 4 → ℂ)) := by
        intro z' x y hx'
        have hsub : Submodule.span ℂ ({M z' *ᵥ x} : Set _) ≤ LinearMap.range (M z').mulVecLin := by
          rw [Submodule.span_le]; rintro _ rfl; exact ⟨x, rfl⟩
        have heq := Submodule.eq_of_le_of_finrank_le hsub (by rw [finrank_span_singleton hx']; exact hrk1 z')
        rw [heq]; exact ⟨y, rfl⟩
      have hnotmem : M z *ᵥ u ∉ LinearMap.range (M z₀).mulVecLin := by
        intro hmem; apply hnotle; rintro _ ⟨x, rfl⟩
        have h1 := hspan_of_rk1 z u x hne0
        rw [Submodule.mem_span_singleton] at h1; rcases h1 with ⟨c, hc⟩
        change M z *ᵥ x ∈ LinearMap.range (M z₀).mulVecLin
        rw [← hc]; exact Submodule.smul_mem _ _ hmem
      have h1 := hspan_of_rk1 z u v₁ hne0
      have hsum_u : M (z₀ + z) *ᵥ u = M z *ᵥ u := by
        rw [map_add, Matrix.add_mulVec]; have hu0 : M z₀ *ᵥ u = 0 := hu; rw [hu0, zero_add]
      have h2 := hspan_of_rk1 (z₀ + z) u v₁ (by rw [hsum_u]; exact hne0)
      rw [hsum_u] at h2
      have hu0_mem : u₀ ∈ Submodule.span ℂ ({M z *ᵥ u} : Set _) := by
        have heq : u₀ = M (z₀ + z) *ᵥ v₁ - M z *ᵥ v₁ := by rw [map_add, Matrix.add_mulVec]; simp [u₀]
        rw [heq]; exact Submodule.sub_mem _ h2 h1
      rw [Submodule.mem_span_singleton] at hu0_mem; rcases hu0_mem with ⟨c, hc⟩
      have hc0 : c ≠ 0 := fun h0 => hv₁ (by change u₀ = 0; rw [← hc, h0, zero_smul])
      apply hnotmem; rw [← hspan_r0, Submodule.mem_span_singleton]
      exact ⟨c⁻¹, by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
    have hex1 : ∃ z₁ : Qudit 3, ¬ (LinearMap.range (M z₁).mulVecLin ≤ LinearMap.range (M z₀).mulVecLin) := by
      by_contra h0; push Not at h0
      have hfin := Submodule.finrank_mono (iSup_le h0)
      rw [hfull_img, finrank_top, hdim_r0] at hfin; simp at hfin
    rcases hex1 with ⟨z₁, hz₁⟩
    have hU0_ne : U0 ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hdimU0; omega
    obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0_ne
    apply hu_ne; apply hno_right u; intro z
    by_cases hle : LinearMap.range (M z).mulVecLin ≤ LinearMap.range (M z₀).mulVecLin
    · have hnotle2 : ¬ (LinearMap.range (M (z + z₁)).mulVecLin ≤ LinearMap.range (M z₀).mulVecLin) := by
        intro hsub; apply hz₁; rintro _ ⟨x, rfl⟩
        have h3 := Submodule.sub_mem _ (hsub ⟨x, rfl⟩) (hle ⟨x, rfl⟩)
        simpa [map_add, Matrix.add_mulVec] using h3
      have h1 := hkill_indep (z + z₁) hnotle2 u hu_mem
      have h2 := hkill_indep z₁ hz₁ u hu_mem
      rw [map_add, Matrix.add_mulVec, h2, add_zero] at h1; exact h1
    · exact hkill_indep z hle u hu_mem
  rcases hex_rk2 with ⟨z₀, hz₀_rk2⟩
  -- Step 1: Build invertible `P ∈ M₄(ℂ)` and `Q ∈ M₃(ℂ)` such that `P * M z₀ * Q = [[1,0,0],[0,1,0],[0,0,0],[0,0,0]]`!
  let K0 : Submodule ℂ (Fin 3 → ℂ) := LinearMap.ker (M z₀).mulVecLin
  have hdimK0 : Module.finrank ℂ K0 = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (M z₀).mulVecLin
    have h3 : Module.finrank ℂ (Fin 3 → ℂ) = 3 := by simp
    rw [h3, hz₀_rk2] at hrn; change Module.finrank ℂ (LinearMap.ker (M z₀).mulVecLin) = 1; omega
  obtain ⟨C0, hC0⟩ := Submodule.exists_isCompl K0
  have hdimC0 : Module.finrank ℂ C0 = 2 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hC0
    have h3 : Module.finrank ℂ (Fin 3 → ℂ) = 3 := by simp
    rw [h3, hdimK0] at hsum; omega
  let bC0 : Module.Basis (Fin 2) ℂ C0 := Module.finBasisOfFinrankEq ℂ C0 hdimC0
  let bK0 : Module.Basis (Fin 1) ℂ K0 := Module.finBasisOfFinrankEq ℂ K0 hdimK0
  let qVec : Fin 3 → (Fin 3 → ℂ) := ![(bC0 0).val, (bC0 1).val, (bK0 0).val]
  let Qmat : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => qVec j i
  have hQ_mulVec_single : ∀ j : Fin 3, Qmat *ᵥ Pi.single j 1 = qVec j := fun j => by
    ext i; simp [Qmat, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hq_li : LinearIndependent ℂ qVec := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_three] at hg
    have hmemC : g 0 • (bC0 0).val + g 1 • (bC0 1).val ∈ C0 :=
      C0.add_mem (C0.smul_mem _ (bC0 0).2) (C0.smul_mem _ (bC0 1).2)
    have hmemK : g 2 • (bK0 0).val ∈ K0 := K0.smul_mem _ (bK0 0).2
    have heqCK : g 2 • (bK0 0).val = -(g 0 • (bC0 0).val + g 1 • (bC0 1).val) :=
      eq_neg_of_add_eq_zero_right (by simpa [qVec] using hg)
    have hzeroK : g 2 • (bK0 0).val = 0 := by
      have hin : g 2 • (bK0 0).val ∈ K0 ⊓ C0 := ⟨hmemK, heqCK ▸ C0.neg_mem hmemC⟩
      rwa [hC0.inf_eq_bot, Submodule.mem_bot] at hin
    have hg2 : g 2 = 0 := by
      have hdep : g 2 • bK0 0 = 0 := Subtype.ext hzeroK
      exact Fintype.linearIndependent_iff.mp bK0.linearIndependent (fun _ => g 2) (by simpa using hdep) 0
    have hzeroC : g 0 • bC0 0 + g 1 • bC0 1 = 0 := by
      apply Subtype.ext; simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_zero]
      have h1 : g 0 • (bC0 0).val + g 1 • (bC0 1).val + g 2 • (bK0 0).val = 0 := by simpa [qVec] using hg
      rwa [hg2, zero_smul, add_zero] at h1
    have hg01 := Fintype.linearIndependent_iff.mp bC0.linearIndependent ![g 0, g 1] (by rw [Fin.sum_univ_two]; exact hzeroC)
    intro i; fin_cases i
    · exact hg01 0
    · exact hg01 1
    · exact hg2
  have hQ_unit : IsUnit Qmat.det := by
    rw [isUnit_iff_ne_zero]; intro hd0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0
    have hsum : ∑ j : Fin 3, v j • qVec j = 0 := by
      ext i; have hi := congr_fun hv0 i
      simpa [Qmat, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hi
    exact hv_ne (funext (Fintype.linearIndependent_iff.mp hq_li v hsum))
  -- Build invertible `Pmat ∈ M₄(ℂ)` mapping `M z₀ *ᵥ qVec 0 ↦ e₀`, `M z₀ *ᵥ qVec 1 ↦ e₁`!
  let p0 : Fin 4 → ℂ := M z₀ *ᵥ qVec 0
  let p1 : Fin 4 → ℂ := M z₀ *ᵥ qVec 1
  have hp01_li : LinearIndependent ℂ ![p0, p1] := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
    have hker : g 0 • (bC0 0).val + g 1 • (bC0 1).val ∈ K0 := by
      change M z₀ *ᵥ (g 0 • (bC0 0).val + g 1 • (bC0 1).val) = 0
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; exact hg
    have hmemC : g 0 • (bC0 0).val + g 1 • (bC0 1).val ∈ C0 :=
      C0.add_mem (C0.smul_mem _ (bC0 0).2) (C0.smul_mem _ (bC0 1).2)
    have hzero : g 0 • bC0 0 + g 1 • bC0 1 = 0 := by
      apply Subtype.ext
      have hin : g 0 • (bC0 0).val + g 1 • (bC0 1).val ∈ K0 ⊓ C0 := ⟨hker, hmemC⟩
      rwa [hC0.inf_eq_bot, Submodule.mem_bot] at hin
    exact Fintype.linearIndependent_iff.mp bC0.linearIndependent g (by rw [Fin.sum_univ_two]; exact hzero)
  let R0 : Submodule ℂ (Fin 4 → ℂ) := Submodule.span ℂ (Set.range ![p0, p1])
  have hdimR0 : Module.finrank ℂ R0 = 2 := by rw [finrank_span_eq_card hp01_li, Fintype.card_fin]
  obtain ⟨D0, hD0⟩ := Submodule.exists_isCompl R0
  have hdimD0 : Module.finrank ℂ D0 = 2 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hD0
    have h4 : Module.finrank ℂ (Fin 4 → ℂ) = 4 := by simp
    rw [h4, hdimR0] at hsum; omega
  let bD0 : Module.Basis (Fin 2) ℂ D0 := Module.finBasisOfFinrankEq ℂ D0 hdimD0
  let pVec : Fin 4 → (Fin 4 → ℂ) := ![p0, p1, (bD0 0).val, (bD0 1).val]
  let Pinv : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j => pVec j i
  have hp_li : LinearIndependent ℂ pVec := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_four] at hg
    have hmemR : g 0 • p0 + g 1 • p1 ∈ R0 :=
      R0.add_mem (R0.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩)) (R0.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))
    have hmemD : g 2 • (bD0 0).val + g 3 • (bD0 1).val ∈ D0 :=
      D0.add_mem (D0.smul_mem _ (bD0 0).2) (D0.smul_mem _ (bD0 1).2)
    have hsum' : (g 0 • p0 + g 1 • p1) + (g 2 • (bD0 0).val + g 3 • (bD0 1).val) = 0 := by
      simpa [pVec, add_assoc] using hg
    have hzeroD : g 2 • (bD0 0).val + g 3 • (bD0 1).val = 0 := by
      have hin : g 2 • (bD0 0).val + g 3 • (bD0 1).val ∈ R0 ⊓ D0 :=
        ⟨(eq_neg_of_add_eq_zero_right hsum') ▸ R0.neg_mem hmemR, hmemD⟩
      rwa [hD0.inf_eq_bot, Submodule.mem_bot] at hin
    have hzeroR : g 0 • p0 + g 1 • p1 = 0 := by rwa [hzeroD, add_zero] at hsum'
    have hg01 := Fintype.linearIndependent_iff.mp hp01_li ![g 0, g 1] (by rw [Fin.sum_univ_two]; exact hzeroR)
    have hg23 := Fintype.linearIndependent_iff.mp bD0.linearIndependent ![g 2, g 3] (by
      rw [Fin.sum_univ_two]; exact Subtype.ext hzeroD)
    intro i; fin_cases i
    · exact hg01 0
    · exact hg01 1
    · exact hg23 0
    · exact hg23 1
  have hPinv_unit : IsUnit Pinv.det := by
    rw [isUnit_iff_ne_zero]; intro hd0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0
    have hsum : ∑ j : Fin 4, v j • pVec j = 0 := by
      ext i; have hi := congr_fun hv0 i
      simp only [Pinv, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hi]; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    exact hv_ne (funext (Fintype.linearIndependent_iff.mp hp_li v hsum))
  let Pmat : Matrix (Fin 4) (Fin 4) ℂ := Pinv⁻¹
  let N : Qudit 3 →ₗ[ℂ] Matrix (Fin 4) (Fin 3) ℂ :=
    { toFun := fun z => Pmat * M z * Qmat
      map_add' := fun z₁ z₂ => by simp [map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c z => by simp [map_smul, Matrix.mul_smul, Matrix.smul_mul] }
  have hN_z0 : N z₀ = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0], ![0, 0, 0]] := by
    have hmul : Pinv * (Pmat * M z₀ * Qmat) = M z₀ * Qmat := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPinv_unit, Matrix.one_mul]
    have hmul2 : Pinv * Matrix.of (![![1, 0, 0], ![0, 1, 0], ![0, 0, 0], ![0, 0, 0]] : Fin 4 → Fin 3 → ℂ) = M z₀ * Qmat := by
      ext i j
      have hcol : (M z₀ * Qmat) i j = (M z₀ *ᵥ qVec j) i := by
        rw [← hQ_mulVec_single j, Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hcol]
      fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_four, Pinv, pVec, p0]
      · simp [Matrix.mul_apply, Fin.sum_univ_four, Pinv, pVec, p1]
      · have h0 : M z₀ *ᵥ qVec 2 = 0 := (bK0 0).2
        simp [Matrix.mul_apply, Fin.sum_univ_four, h0]
    have heq : Pinv * N z₀ = Pinv * Matrix.of (![![1, 0, 0], ![0, 1, 0], ![0, 0, 0], ![0, 0, 0]] : Fin 4 → Fin 3 → ℂ) :=
      hmul.trans hmul2.symm
    have hinv := congr_arg (Pmat * ·) heq
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPinv_unit, Matrix.one_mul, Matrix.one_mul] at hinv
    exact hinv
  have hN_rk : ∀ z : Qudit 3, Module.finrank ℂ (LinearMap.range (N z).mulVecLin) ≤ 2 := by
    intro z
    have hle : LinearMap.range (N z).mulVecLin ≤ (LinearMap.range (M z).mulVecLin).map Pmat.mulVecLin := by
      rintro _ ⟨v, rfl⟩; refine ⟨M z *ᵥ (Qmat *ᵥ v), ⟨Qmat *ᵥ v, rfl⟩, ?_⟩
      simp [N, Matrix.mulVec_mulVec]
    exact ((Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)).trans (hrk z)
  have hN_no_right : ∀ v : Fin 3 → ℂ, (∀ z : Qudit 3, N z *ᵥ v = 0) → v = 0 := by
    intro v hv
    have hQv : Qmat *ᵥ v = 0 := hno_right (Qmat *ᵥ v) fun z => by
      have h1 : Pinv *ᵥ (N z *ᵥ v) = 0 := by rw [hv z, Matrix.mulVec_zero]
      change Pinv *ᵥ ((Pinv⁻¹ * M z * Qmat) *ᵥ v) = 0 at h1
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hPinv_unit, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1
      exact h1
    have h2 : Qmat⁻¹ *ᵥ (Qmat *ᵥ v) = 0 := by rw [hQv, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQ_unit, Matrix.one_mulVec] at h2
    exact h2
  have hN_full : (⨆ z : Qudit 3, LinearMap.range (N z).mulVecLin) = ⊤ := by
    rw [eq_top_iff]; intro w _
    have hw : Pinv *ᵥ w ∈ (⨆ z : Qudit 3, LinearMap.range (M z).mulVecLin) := by rw [hfull_img]; trivial
    have hmap := Submodule.mem_map_of_mem (f := Pmat.mulVecLin) hw
    rw [Submodule.map_iSup] at hmap
    have heq_w : Pmat *ᵥ (Pinv *ᵥ w) = w := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hPinv_unit, Matrix.one_mulVec]
    have hle_sup : (⨆ z : Qudit 3, (LinearMap.range (M z).mulVecLin).map Pmat.mulVecLin) ≤
        ⨆ z : Qudit 3, LinearMap.range (N z).mulVecLin := by
      refine iSup_le fun z => ?_
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      refine Submodule.mem_iSup_of_mem z ⟨Qmat⁻¹ *ᵥ x, ?_⟩
      simp [N, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQ_unit]
    exact hle_sup (heq_w ▸ hmap)
  obtain ⟨U_N, hUN_dim, kN, hkN_ne, hUN_comp⟩ :=
    bounded_rank2_mat43_step2 N z₀ hN_z0 hN_rk hN_no_right hN_full
  have hQ_inj : Function.Injective Qmat.mulVecLin := fun v₁ v₂ h1 => by
    have h2 := congr_arg (Qmat⁻¹ *ᵥ ·) h1
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQ_unit] using h2
  refine ⟨U_N.map Qmat.mulVecLin,
    by rw [← (Submodule.equivMapOfInjective Qmat.mulVecLin hQ_inj U_N).finrank_eq, hUN_dim],
    Pinv *ᵥ kN, fun h0 => hkN_ne (by
      have h1 := congr_arg (Pmat *ᵥ ·) h0
      simpa [Pmat, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hPinv_unit] using h1),
    fun z v hv => ?_⟩
  rcases hv with ⟨u, hu, rfl⟩
  have hm := hUN_comp z u hu
  rw [Submodule.mem_span_singleton] at hm ⊢
  rcases hm with ⟨α, hα⟩
  refine ⟨α, ?_⟩
  have h1 := congr_arg (Pinv *ᵥ ·) hα
  rw [Matrix.mulVec_smul] at h1
  change α • (Pinv *ᵥ kN) = Pinv *ᵥ ((Pmat * M z * Qmat) *ᵥ u) at h1
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hPinv_unit, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1
  exact h1
set_option maxHeartbeats 1600000 in
/-- **Branch 3A Closure (`dim K = 4, g_3 = 3, g_4 ≥ 4`)**:
    For EVERY qutrit `h` with `dim opKerQ h = 4`, `dim G_3(h) = 3`, `4 ≤ dim G_4(h)`,
    and `(IsFF1DOpenQ h 6 ∨ IsFF1DPeriodicQ h 5)`, `h` is open FF for EVERY `L`! -/
theorem qutrit_dimK_four_g3_three_g4_ge_four_ff (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 4)
    (hdim3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 3)
    (hdim4 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 4))
    (hff : IsFF1DOpenQ h 6 ∨ IsFF1DPeriodicQ h 5) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  classical
  -- Helper: if `dim sliceSpanL3 h' = 4` (full left-slice span) with `dim K = 4, g_3 = 3, g_4 ≥ 4`,
  -- then `∀ L, IsFF1DOpenQ h' L` unconditionally!
  have hfull_side : ∀ (h' : TwoQuditOp 3),
      Module.finrank ℂ (opKerQ h') = 4 →
      Module.finrank ℂ (GroundSpace1DOpenQ h' 3) = 3 →
      4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h' 4) →
      Module.finrank ℂ (sliceSpanL3 h') = 4 →
      ∀ L : ℕ, IsFF1DOpenQ h' L := by
    intro h' hK' h3' h4' hKL4
    let R' := rowSpaceQ h'
    -- Every `R_z : A_2 → A_3` is NOT surjective (else `algMulR_surjective_succ` gives `g_4 ≤ g_3 = 3`).
    have hnot_surjR : ∀ z : Qudit 3, ¬ Function.Surjective (algMulR R' 2 z) := by
      intro z hsurj2
      have hsurj3 := algMulR_surjective_succ (by decide : 1 ≤ 2) R' z hsurj2
      have hrn := LinearMap.finrank_range_add_finrank_ker (algMulR R' 3 z)
      rw [LinearMap.range_eq_top.mpr hsurj3, finrank_top] at hrn
      have hA3 : Module.finrank ℂ (QuadAlg R' 3) = 3 := by
        rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]; exact h3'
      have hA4 : 4 ≤ Module.finrank ℂ (QuadAlg R' 4) := by
        rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]; exact h4'
      change Module.finrank ℂ (QuadAlg R' 4) + _ = Module.finrank ℂ (QuadAlg R' 3) at hrn
      omega
    -- Dualize: `cLast : Qudit 3 →ₗ (G_3 →ₗ opKerQ h')` has rank ≤ 2 for every `z`!
    let b3 : Module.Basis (Fin 3) ℂ (GroundSpace1DOpenQ h' 3) :=
      Module.finBasisOfFinrankEq ℂ (GroundSpace1DOpenQ h' 3) h3'
    let bK : Module.Basis (Fin 4) ℂ (opKerQ h') :=
      Module.finBasisOfFinrankEq ℂ (opKerQ h') hK'
    have hsnoc_memK : ∀ (Φ : GroundSpace1DOpenQ h' 3) (z : Qudit 3),
        (fun p : Fin 3 × Fin 3 => ∑ c : Fin 3, z c * Φ.val ![p.1, p.2, c]) ∈ opKerQ h' := fun Φ z => by
      have heq : (fun p : Fin 3 × Fin 3 => ∑ c : Fin 3, z c * Φ.val ![p.1, p.2, c]) =
          ∑ c : Fin 3, z c • (fun p : Fin 3 × Fin 3 => Φ.val ![p.1, p.2, c]) := by
        ext ⟨a, b⟩; simp [Finset.sum_apply]
      rw [heq]; refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_
      exact sliceSpanL3_le_opKerQ h' (Submodule.subset_span ⟨Φ.val, Φ.2, c, rfl⟩)
    let M : Qudit 3 →ₗ[ℂ] Matrix (Fin 4) (Fin 3) ℂ :=
      { toFun := fun z => Matrix.of fun i j =>
          bK.repr ⟨fun p => ∑ c : Fin 3, z c * (b3 j).val ![p.1, p.2, c], hsnoc_memK (b3 j) z⟩ i
        map_add' := fun z₁ z₂ => by
          ext i j; simp only [Matrix.of_apply, Matrix.add_apply]
          have heq : (⟨fun p => ∑ c : Fin 3, (z₁ + z₂) c * (b3 j).val ![p.1, p.2, c], hsnoc_memK (b3 j) (z₁ + z₂)⟩ : opKerQ h') =
              ⟨fun p => ∑ c : Fin 3, z₁ c * (b3 j).val ![p.1, p.2, c], hsnoc_memK (b3 j) z₁⟩ +
              ⟨fun p => ∑ c : Fin 3, z₂ c * (b3 j).val ![p.1, p.2, c], hsnoc_memK (b3 j) z₂⟩ := by
            apply Subtype.ext; ext ⟨a, b⟩; simp [add_mul, Finset.sum_add_distrib]
          rw [heq, map_add, FunLike.coe_add, Pi.add_apply]
        map_smul' := fun α z => by
          ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
          have heq : (⟨fun p => ∑ c : Fin 3, (α • z) c * (b3 j).val ![p.1, p.2, c], hsnoc_memK (b3 j) (α • z)⟩ : opKerQ h') =
              α • ⟨fun p => ∑ c : Fin 3, z c * (b3 j).val ![p.1, p.2, c], hsnoc_memK (b3 j) z⟩ := by
            apply Subtype.ext; ext ⟨a, b⟩; simp [Finset.mul_sum, mul_assoc]
          rw [heq, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] }
    have hM_mulVec : ∀ (z : Qudit 3) (v : Fin 3 → ℂ),
        bK.repr.symm ((Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 4)).symm (M z *ᵥ v)) =
          ⟨fun p => ∑ c : Fin 3, z c * (∑ j : Fin 3, v j • b3 j : GroundSpace1DOpenQ h' 3).val ![p.1, p.2, c],
            hsnoc_memK (∑ j : Fin 3, v j • b3 j) z⟩ := by
      intro z v; apply bK.repr.injective; ext i
      rw [LinearEquiv.apply_symm_apply]
      change (M z *ᵥ v) i = bK.repr _ i
      have hsum : (⟨fun p => ∑ c : Fin 3, z c * (∑ j : Fin 3, v j • b3 j : GroundSpace1DOpenQ h' 3).val ![p.1, p.2, c],
            hsnoc_memK _ z⟩ : opKerQ h') =
          ∑ j : Fin 3, v j • ⟨fun p => ∑ c : Fin 3, z c * (b3 j).val ![p.1, p.2, c], hsnoc_memK (b3 j) z⟩ := by
        apply Subtype.ext; ext ⟨a, b⟩
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun c _ => by ring
      rw [hsum, map_sum]
      have hfs : (∑ j : Fin 3, bK.repr (v j • ⟨fun p => ∑ c : Fin 3, z c * (b3 j).val ![p.1, p.2, c],
            hsnoc_memK (b3 j) z⟩)) i =
          ∑ j : Fin 3, (bK.repr (v j • ⟨fun p => ∑ c : Fin 3, z c * (b3 j).val ![p.1, p.2, c],
            hsnoc_memK (b3 j) z⟩)) i := by
        have hlin := congr_fun (map_sum (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 4))
          (fun j : Fin 3 => bK.repr (v j • ⟨fun p => ∑ c : Fin 3, z c * (b3 j).val ![p.1, p.2, c],
            hsnoc_memK (b3 j) z⟩)) Finset.univ) i
        simp
      rw [hfs]
      simp only [Matrix.mulVec, dotProduct, M, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
        map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    -- Check the 3 hypotheses of `bounded_rank2_mat43_compression`!
    have hM_rk : ∀ z : Qudit 3, Module.finrank ℂ (LinearMap.range (M z).mulVecLin) ≤ 2 := by
      intro z; by_contra hgt
      have h3 : Module.finrank ℂ (LinearMap.range (M z).mulVecLin) = 3 := by
        have hle := LinearMap.finrank_range_le (M z).mulVecLin
        simp at hle; omega
      have hinj : Function.Injective (M z).mulVecLin := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
        have hrn := LinearMap.finrank_range_add_finrank_ker (M z).mulVecLin
        rw [h3] at hrn; have h3' : Module.finrank ℂ (Fin 3 → ℂ) = 3 := by simp
        rw [h3'] at hrn
        have hkb : LinearMap.ker (M z).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        rwa [hkb, Submodule.mem_bot] at hv
      -- Injectivity of `M z` implies `algMulR R' 2 z : A_2 → A_3` is SURJECTIVE, contradicting `hnot_surjR z`!
      apply hnot_surjR z
      rw [← LinearMap.range_eq_top]; by_contra hne_top
      have hlt : Module.finrank ℂ (LinearMap.range (algMulR R' 2 z)) < Module.finrank ℂ (QuadAlg R' 3) := by
        have := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne_top)
        rwa [finrank_top] at this
      -- Pick a nonzero `Φ ∈ G_3` orthogonal to `range (algMulR R' 2 z)`!
      let rng := LinearMap.range (algMulR R' 2 z)
      let bRng := Module.finBasis ℂ rng
      let evalR : GroundSpace1DOpenQ h' 3 →ₗ[ℂ] (Fin (Module.finrank ℂ rng) → ℂ) :=
        { toFun := fun Φ i =>
            let v := Classical.choose (Submodule.mkQ_surjective (QuadIdeal R' 3) (bRng i).val)
            v ⬝ᵥ Φ.val
          map_add' := fun Φ₁ Φ₂ => by ext i; simp [dotProduct_add]
          map_smul' := fun α Φ => by ext i; simp [dotProduct_smul] }
      have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker evalR) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker evalR
        have hdimG3 : Module.finrank ℂ (GroundSpace1DOpenQ h' 3) = Module.finrank ℂ (QuadAlg R' 3) :=
          finrank_groundSpace1DOpenQ_eq_finrank_quadAlg h' 3
        have hle : Module.finrank ℂ (LinearMap.range evalR) ≤ Module.finrank ℂ rng :=
          (Submodule.finrank_le _).trans (by simp)
        change Module.finrank ℂ rng < Module.finrank ℂ (QuadAlg R' 3) at hlt
        rw [← hdimG3] at hlt; omega
      have hker_ne : LinearMap.ker evalR ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hker_pos; omega
      obtain ⟨Φ, hΦ_ker, hΦ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      let v : Fin 3 → ℂ := fun j => b3.repr Φ j
      have hv_ne : v ≠ 0 := fun h0 => hΦ_ne (b3.repr.injective (by ext j; simpa [v] using congr_fun h0 j))
      have hΦ_eq : ∑ j : Fin 3, v j • b3 j = Φ := b3.sum_repr Φ
      have hMzv : M z *ᵥ v = 0 := by
        have h1 := hM_mulVec z v; rw [hΦ_eq] at h1
        have hzeroK : (⟨fun p => ∑ c : Fin 3, z c * Φ.val ![p.1, p.2, c], hsnoc_memK Φ z⟩ : opKerQ h') = 0 := by
          apply Subtype.ext; ext ⟨a, b⟩
          -- Pairing `e_{(a,b)}` with `∑ c, z c * Φ ![a, b, c]` equals `mulRQ z (e_{![a,b]}) ⬝ᵥ Φ = 0`!
          let e2 : QState 3 (Fin 2) := Pi.single ![a, b] 1
          let q3 : rng := ⟨algMulR R' 2 z ((QuadIdeal R' 2).mkQ e2), ⟨_, rfl⟩⟩
          have hrep := (bRng.sum_repr q3).symm
          have hdiff : mulRQ z e2 - ∑ i : Fin (Module.finrank ℂ rng),
              bRng.repr q3 i • Classical.choose (Submodule.mkQ_surjective (QuadIdeal R' 3) (bRng i).val) ∈
              QuadIdeal R' 3 := by
            rw [← Submodule.Quotient.mk_eq_zero]
            change (QuadIdeal R' 3).mkQ (mulRQ z e2 - ∑ i : Fin (Module.finrank ℂ rng),
              bRng.repr q3 i • Classical.choose (Submodule.mkQ_surjective (QuadIdeal R' 3) (bRng i).val)) = 0
            rw [map_sub, map_sum]
            have hrhs : ∑ i : Fin (Module.finrank ℂ rng),
                (QuadIdeal R' 3).mkQ (bRng.repr q3 i • Classical.choose (Submodule.mkQ_surjective (QuadIdeal R' 3) (bRng i).val)) =
                q3.val := by
              have h1' : ∑ i : Fin (Module.finrank ℂ rng), bRng.repr q3 i • (bRng i).val = q3.val := by
                have := congr_arg Subtype.val hrep.symm
                simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at this
                exact this
              rw [← h1']; refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_smul, Classical.choose_spec (Submodule.mkQ_surjective (QuadIdeal R' 3) (bRng i).val)]
            rw [hrhs]; exact sub_self _
          have hdot0 := dotProduct_eq_zero_of_mem_quadIdeal h' hdiff Φ.2
          rw [sub_dotProduct, sum_dotProduct] at hdot0
          have hsum0 : ∑ i : Fin (Module.finrank ℂ rng),
              (bRng.repr q3 i • Classical.choose (Submodule.mkQ_surjective (QuadIdeal R' 3) (bRng i).val)) ⬝ᵥ Φ.val = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [smul_dotProduct, smul_eq_mul]
            have hi0 : (Classical.choose (Submodule.mkQ_surjective (QuadIdeal R' 3) (bRng i).val)) ⬝ᵥ Φ.val = 0 :=
              congr_fun hΦ_ker i
            rw [hi0, mul_zero]
          rw [hsum0, sub_zero] at hdot0
          have hpair : mulRQ z e2 ⬝ᵥ Φ.val = ∑ c : Fin 3, z c * Φ.val ![a, b, c] := by
            let e3 : (Fin 2 → Fin 3) × Fin 3 ≃ (Fin 3 → Fin 3) :=
              { toFun := fun p => Fin.snoc p.1 p.2, invFun := fun s => (Fin.init s, s 2),
                left_inv := fun ⟨u, c⟩ => Prod.ext (by ext i; fin_cases i <;> rfl) (by rfl),
                right_inv := fun s => Fin.snoc_init_self s }
            rw [dotProduct, ← Fintype.sum_equiv e3 _ _ (fun _ => rfl), Fintype.sum_prod_type]
            rw [Finset.sum_eq_single ![a, b]]
            · refine Finset.sum_congr rfl fun c _ => ?_
              have hsn : Fin.snoc (α := fun _ => Fin 3) ![a, b] c = ![a, b, c] := by funext k; fin_cases k <;> rfl
              have hinit : Fin.init ![a, b, c] = ![a, b] := by funext k; fin_cases k <;> rfl
              simp [e3, mulRQ, hsn, hinit, e2]
            · intro t _ ht; refine Finset.sum_eq_zero fun c _ => ?_
              have hinit : Fin.init (Fin.snoc (α := fun _ => Fin 3) t c) = t := by funext k; fin_cases k <;> rfl
              simp [e3, mulRQ, hinit, e2, ht]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          rwa [hpair] at hdot0
        rw [hzeroK] at h1
        have h2 := congr_arg bK.repr h1
        rw [LinearEquiv.apply_symm_apply, map_zero] at h2
        ext i; exact congr_fun (congr_arg (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 4)) h2) i
      exact hv_ne (hinj (by simpa using hMzv))
    have hM_no_right : ∀ v : Fin 3 → ℂ, (∀ z : Qudit 3, M z *ᵥ v = 0) → v = 0 := by
      intro v hv
      have hΦ0 : (∑ j : Fin 3, v j • b3 j : GroundSpace1DOpenQ h' 3) = 0 := by
        apply Subtype.ext; ext s
        have h1 := hM_mulVec (Pi.single (s 2) 1) v
        rw [hv (Pi.single (s 2) 1), map_zero, map_zero] at h1
        have h2 := congr_fun (congr_arg Subtype.val h1.symm) (s 0, s 1)
        simp only [Submodule.coe_zero, Pi.zero_apply] at h2
        rw [Finset.sum_eq_single (s 2)] at h2
        · have hs : ![s 0, s 1, s 2] = s := by funext k; fin_cases k <;> rfl
          simpa [hs] using h2
        · intro c _ hc; simp [hc]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      exact funext (Fintype.linearIndependent_iff.mp b3.linearIndependent v hΦ0)
    have hM_full : (⨆ z : Qudit 3, LinearMap.range (M z).mulVecLin) = ⊤ := by
      have hKL_eq : sliceSpanL3 h' = opKerQ h' :=
        Submodule.eq_of_le_of_finrank_le (sliceSpanL3_le_opKerQ h') (by omega)
      let eK : (Fin 4 → ℂ) ≃ₗ[ℂ] opKerQ h' :=
        (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 4)).symm.trans bK.repr.symm
      let toK : (Fin 4 → ℂ) →ₗ[ℂ] TwoQudit 3 := (opKerQ h').subtype.comp eK.toLinearMap
      have htoK_inj : Function.Injective toK := Subtype.val_injective.comp eK.injective
      have hKL_le : sliceSpanL3 h' ≤ (⨆ z : Qudit 3, LinearMap.range (M z).mulVecLin).map toK := by
        rw [sliceSpanL3, Submodule.span_le]; rintro _ ⟨Φ, hΦ, c, rfl⟩
        refine ⟨M (Pi.single c 1) *ᵥ (fun j => b3.repr ⟨Φ, hΦ⟩ j),
          Submodule.mem_iSup_of_mem (Pi.single c 1) ⟨fun j => b3.repr ⟨Φ, hΦ⟩ j, rfl⟩, ?_⟩
        have h1 := hM_mulVec (Pi.single c 1) (fun j => b3.repr ⟨Φ, hΦ⟩ j)
        have hrep : (∑ j : Fin 3, b3.repr ⟨Φ, hΦ⟩ j • b3 j : GroundSpace1DOpenQ h' 3) = ⟨Φ, hΦ⟩ := b3.sum_repr _
        rw [hrep] at h1
        have htoK_val : toK (M (Pi.single c 1) *ᵥ fun j => b3.repr ⟨Φ, hΦ⟩ j) =
            (bK.repr.symm ((Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 4)).symm
              (M (Pi.single c 1) *ᵥ fun j => b3.repr ⟨Φ, hΦ⟩ j))).val := rfl
        rw [htoK_val, h1]; ext ⟨a, b⟩; dsimp only
        rw [Finset.sum_eq_single c]; · simp
        · intro e _ he; simp [he]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [eq_top_iff]; intro w _
      have hw_mem : toK w ∈ sliceSpanL3 h' := hKL_eq.symm ▸ (eK w).2
      rcases hKL_le hw_mem with ⟨w', hw', hEq⟩
      rwa [htoK_inj hEq] at hw'
    -- Apply `bounded_rank2_mat43_compression`!
    obtain ⟨U, hU_dim, k₀_vec, hk₀_vec_ne, hcomp⟩ :=
      bounded_rank2_mat43_compression M hM_rk hM_no_right hM_full
    -- Translate `(U, k₀_vec)` back to `U_G ≤ G_3` (dim 2) and `k₀ ∈ opKerQ h'` (`k₀ ≠ 0`) such that
    -- `∀ Φ ∈ U_G, ∀ c, Φ(·, ·, c) ∈ span {k₀}`!
    let k₀ : TwoQudit 3 := (bK.repr.symm ((Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 4)).symm k₀_vec)).val
    have hk₀_mem : k₀ ∈ opKerQ h' := (bK.repr.symm ((Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 4)).symm k₀_vec)).2
    have hk₀_ne : k₀ ≠ 0 := fun h0 => hk₀_vec_ne (by
      have h1 : bK.repr.symm ((Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 4)).symm k₀_vec) = 0 := Subtype.ext h0
      have h2 := congr_arg bK.repr h1; rw [LinearEquiv.apply_symm_apply, map_zero] at h2
      ext i; exact congr_fun (congr_arg (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 4)) h2) i)
    let toG3 : (Fin 3 → ℂ) ≃ₗ[ℂ] GroundSpace1DOpenQ h' 3 :=
      (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 3)).symm.trans b3.repr.symm
    let U_G : Submodule ℂ (GroundSpace1DOpenQ h' 3) := U.map toG3.toLinearMap
    have hUG_dim : Module.finrank ℂ U_G = 2 := by rw [LinearEquiv.finrank_map_eq, hU_dim]
    -- Every `Φ ∈ U_G` factors as `Φ ![a, b, c] = k₀ (a, b) * y c` for a unique `y : Qudit 3`!
    have hUG_fac : ∀ Φ ∈ U_G, ∃ y : Qudit 3, ∀ s : Fin 3 → Fin 3, Φ.val s = k₀ (s 0, s 1) * y (s 2) := by
      rintro Φ ⟨u, hu, rfl⟩
      have hget : ∀ c : Fin 3, ∃ α : ℂ, (fun p : Fin 3 × Fin 3 => (toG3 u).val ![p.1, p.2, c]) = α • k₀ := fun c => by
        have hm := hcomp (Pi.single c 1) u hu
        rw [Submodule.mem_span_singleton] at hm; rcases hm with ⟨α, hα⟩
        refine ⟨α, ?_⟩
        have h1 := hM_mulVec (Pi.single c 1) u
        have hto : (∑ j : Fin 3, u j • b3 j : GroundSpace1DOpenQ h' 3) = toG3 u := by
          have hto_eq : toG3 u = b3.repr.symm ((Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 3)).symm u) := rfl
          rw [hto_eq]
          apply b3.repr.injective
          rw [LinearEquiv.apply_symm_apply, map_sum]
          apply (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 3)).injective
          rw [LinearEquiv.apply_symm_apply, map_sum]
          ext j
          simp [Finset.sum_apply, map_smul, Module.Basis.repr_self]
        rw [hto, ← hα, map_smul, map_smul] at h1
        have h2 := congr_arg Subtype.val h1.symm
        ext ⟨a, b⟩
        have h3 := congr_fun h2 (a, b)
        simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul] at h3
        rw [Finset.sum_eq_single c] at h3
        · simpa [k₀] using h3
        · intro e _ he; simp [he]
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
      choose y hy using hget
      refine ⟨y, fun s => ?_⟩
      have h1 := congr_fun (hy (s 2)) (s 0, s 1)
      have hs : ![s 0, s 1, s 2] = s := by funext k; fin_cases k <;> rfl
      simp only [hs, Pi.smul_apply, smul_eq_mul] at h1
      change (toG3 u).val s = k₀ (s 0, s 1) * y (s 2)
      rw [h1]; ring
    let bU : Module.Basis (Fin 2) ℂ U := Module.finBasisOfFinrankEq ℂ U hU_dim
    let Φ₀ : GroundSpace1DOpenQ h' 3 := toG3 (bU 0).val
    let Φ₁ : GroundSpace1DOpenQ h' 3 := toG3 (bU 1).val
    obtain ⟨y₀, hy₀⟩ := hUG_fac Φ₀ ⟨(bU 0).val, (bU 0).2, rfl⟩
    obtain ⟨y₁, hy₁⟩ := hUG_fac Φ₁ ⟨(bU 1).val, (bU 1).2, rfl⟩
    have hy_li : LinearIndependent ℂ ![y₀, y₁] := by
      rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
      have hdepG : g 0 • Φ₀ + g 1 • Φ₁ = 0 := by
        apply Subtype.ext; ext s
        have hc := congr_fun hg (s 2)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one] at hc
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, hy₀ s, hy₁ s]
        linear_combination k₀ (s 0, s 1) * hc
      have hdepU : g 0 • bU 0 + g 1 • bU 1 = 0 := by
        apply Subtype.ext
        apply toG3.injective
        simpa only [map_add, map_smul, map_zero, Submodule.coe_add, Submodule.coe_smul_of_tower,
          Submodule.coe_zero] using hdepG
      exact Fintype.linearIndependent_iff.mp bU.linearIndependent g (by rw [Fin.sum_univ_two]; exact hdepU)
    let Y : Submodule ℂ (Qudit 3) := Submodule.span ℂ (Set.range ![y₀, y₁])
    have hY_dim : Module.finrank ℂ Y = 2 := by rw [finrank_span_eq_card hy_li, Fintype.card_fin]
    -- Every `y ∈ Y` satisfies `k₀ ⊗ y ∈ G_3`, so `rowSpan(k₀) ⊗ Y ≤ opKerQ h'`!
    let Rk0 : Submodule ℂ (Qudit 3) := Submodule.span ℂ (Set.range fun a : Fin 3 => (fun b : Fin 3 => k₀ (a, b)))
    have hRk0_Y : tensorSubspace Rk0 Y ≤ opKerQ h' := by
      -- First show `(fun b => k₀ (a, b)) ⊗ y_i ∈ opKerQ h'` for all `a, i`!
      have hgen : ∀ (a : Fin 3) (i : Fin 2),
          (fun p : Fin 3 × Fin 3 => k₀ (a, p.1) * (![y₀, y₁] i) p.2) ∈ opKerQ h' := fun a i => by
        have hΦ_mem : (![Φ₀, Φ₁] i).val ∈ GroundSpace1DOpenQ h' 3 := (![Φ₀, Φ₁] i).2
        have hsat := (applyTwoSiteQ_eq_zero_iff h' (by decide : (1 : Fin 3) ≠ ⟨2, by decide⟩) (![Φ₀, Φ₁] i).val).mp
          (hΦ_mem 1 (by decide)) ![a, a, a]
        have heq : (fun p : Fin 3 × Fin 3 => k₀ (a, p.1) * (![y₀, y₁] i) p.2) =
            sliceQ (![Φ₀, Φ₁] i).val 1 ⟨2, by decide⟩ ![a, a, a] := by
          ext ⟨b, c⟩; simp only [sliceQ]
          have hset : setTwoQ ![a, a, a] 1 ⟨2, by decide⟩ b c = ![a, b, c] := by funext k; fin_cases k <;> simp [setTwoQ]
          rw [hset]; fin_cases i
          · exact (hy₀ ![a, b, c]).symm
          · exact (hy₁ ![a, b, c]).symm
        rwa [heq]
      -- Now lift to all `r ∈ Rk0, y ∈ Y`, then all `M ∈ tensorSubspace Rk0 Y`!
      have hten : ∀ r ∈ Rk0, ∀ y ∈ Y, (fun p : Fin 3 × Fin 3 => r p.1 * y p.2) ∈ opKerQ h' := by
        intro r hr y hy
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
        · rintro _ ⟨a, rfl⟩
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
          · rintro _ ⟨i, rfl⟩; exact hgen a i
          · convert (opKerQ h').zero_mem using 1; ext ⟨b, c⟩; simp
          · intro u v _ _ hu hv
            have heq : (fun p : Fin 3 × Fin 3 => k₀ (a, p.1) * (u + v) p.2) =
                (fun p => k₀ (a, p.1) * u p.2) + (fun p => k₀ (a, p.1) * v p.2) := by ext ⟨b, c⟩; simp [mul_add]
            rw [heq]; exact (opKerQ h').add_mem hu hv
          · intro α u _ hu
            have heq : (fun p : Fin 3 × Fin 3 => k₀ (a, p.1) * (α • u) p.2) =
                α • (fun p => k₀ (a, p.1) * u p.2) := by ext ⟨b, c⟩; simp; ring
            rw [heq]; exact (opKerQ h').smul_mem α hu
        · convert (opKerQ h').zero_mem using 1; ext ⟨b, c⟩; simp
        · intro u v _ _ hu hv
          have heq : (fun p : Fin 3 × Fin 3 => (u + v) p.1 * y p.2) =
              (fun p => u p.1 * y p.2) + (fun p => v p.1 * y p.2) := by ext ⟨b, c⟩; simp [add_mul]
          rw [heq]; exact (opKerQ h').add_mem hu hv
        · intro α u _ hu
          have heq : (fun p : Fin 3 × Fin 3 => (α • u) p.1 * y p.2) =
              α • (fun p => u p.1 * y p.2) := by ext ⟨b, c⟩; simp; ring
          rw [heq]; exact (opKerQ h').smul_mem α hu
      intro N hN
      rw [mem_tensorSubspace_iff_slices] at hN
      -- Decompose `N` using basis `bY := Basis.span hy_li` of `Y`!
      let bY : Module.Basis (Fin 2) ℂ Y := Module.Basis.span hy_li
      obtain ⟨Y', hY'⟩ := Submodule.exists_isCompl Y
      let projY : Qudit 3 →ₗ[ℂ] Y :=
        LinearMap.fst ℂ Y Y' ∘ₗ (Submodule.prodEquivOfIsCompl Y Y' hY').symm.toLinearMap
      have hproj_id : ∀ y ∈ Y, (projY y : Qudit 3) = y := fun y hy => by
        have h1 : (Submodule.prodEquivOfIsCompl Y Y' hY').symm y = (⟨y, hy⟩, 0) :=
          (Submodule.prodEquivOfIsCompl Y Y' hY').injective (by rw [LinearEquiv.apply_symm_apply]; simp)
        change ((LinearMap.fst ℂ Y Y') ((Submodule.prodEquivOfIsCompl Y Y' hY').symm y) : Qudit 3) = y
        rw [h1, LinearMap.fst_apply]
      let fY (i : Fin 2) : Qudit 3 := fun b => bY.coord i (projY (Pi.single b 1))
      have hr_mem : ∀ i : Fin 2, (fun a => ∑ b : Fin 3, fY i b * N (a, b)) ∈ Rk0 := fun i => by
        have heq : (fun a => ∑ b : Fin 3, fY i b * N (a, b)) = ∑ b : Fin 3, fY i b • (fun a => N (a, b)) := by
          ext a; simp [Finset.sum_apply]
        rw [heq]; exact Submodule.sum_mem _ fun b _ => Rk0.smul_mem _ (hN.1 b)
      have hN_eq : N = (fun p => (∑ b : Fin 3, fY 0 b * N (p.1, b)) * y₀ p.2) +
          (fun p => (∑ b : Fin 3, fY 1 b * N (p.1, b)) * y₁ p.2) := by
        ext ⟨a, b⟩
        let ya : Y := ⟨fun c => N (a, c), hN.2 a⟩
        have hrep := (bY.sum_repr ya).symm; rw [Fin.sum_univ_two] at hrep
        have hval := congr_fun (congr_arg Subtype.val hrep) b
        have hcoord : ∀ i : Fin 2, bY.repr ya i = ∑ c : Fin 3, fY i c * N (a, c) := fun i => by
          have hexp : (ya : Qudit 3) = ∑ c : Fin 3, N (a, c) • Pi.single c (1 : ℂ) := by
            ext c'; simp [ya, Finset.sum_apply, Pi.single_apply]
          have hlin : bY.coord i (projY (ya : Qudit 3)) = ∑ c : Fin 3, fY i c * N (a, c) := by
            conv_lhs => rw [hexp, map_sum, map_sum]
            simp only [fY, map_smul, smul_eq_mul, mul_comm]
          have hpy : projY (ya : Qudit 3) = ya := Subtype.ext (hproj_id _ ya.2)
          rw [← hlin, hpy, Module.Basis.coord_apply]
        have hb0 : (bY 0 : Qudit 3) = y₀ := by change ((Module.Basis.span hy_li) 0 : Qudit 3) = y₀; rw [Module.Basis.span_apply]; rfl
        have hb1 : (bY 1 : Qudit 3) = y₁ := by change ((Module.Basis.span hy_li) 1 : Qudit 3) = y₁; rw [Module.Basis.span_apply]; rfl
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, hb0, hb1, hcoord 0, hcoord 1] at hval ⊢
        exact hval
      rw [hN_eq]
      exact (opKerQ h').add_mem (hten _ (hr_mem 0) y₀ (Submodule.subset_span ⟨0, rfl⟩))
        (hten _ (hr_mem 1) y₁ (Submodule.subset_span ⟨1, rfl⟩))
    -- Compute `dim Rk0 ∈ {1, 2, 3}` (cannot be `0` since `k₀ ≠ 0`)!
    have hRk0_pos : 0 < Module.finrank ℂ Rk0 := by
      have hex : ∃ a b : Fin 3, k₀ (a, b) ≠ 0 := by
        by_contra hall; push Not at hall; exact hk₀_ne (by ext ⟨a, b⟩; exact hall a b)
      rcases hex with ⟨a, b, hab⟩
      rw [Module.finrank_pos_iff]
      exact ⟨⟨⟨fun c => k₀ (a, c), Submodule.subset_span ⟨a, rfl⟩⟩, 0, fun e => hab (congr_fun (congr_arg Subtype.val e) b)⟩⟩
    -- Notice `dim(tensorSubspace Rk0 Y) = dim(Rk0) * 2 ≤ 4`, so `dim Rk0 ≤ 2`!
    have hdim_Rk0_le2 : Module.finrank ℂ Rk0 ≤ 2 := by
      by_contra hgt
      have hRk0_3 : Module.finrank ℂ Rk0 = 3 := by
        have hle : Module.finrank ℂ Rk0 ≤ 3 := (Submodule.finrank_le _).trans (by simp [Qudit])
        omega
      let bRk : Module.Basis (Fin 3) ℂ Rk0 := Module.finBasisOfFinrankEq ℂ Rk0 hRk0_3
      let emb6 : (Fin 3 × Fin 2 → ℂ) →ₗ[ℂ] TwoQudit 3 :=
        { toFun := fun C p => ∑ ij : Fin 3 × Fin 2, C ij * ((bRk ij.1 : Qudit 3) p.1 * (![y₀, y₁] ij.2) p.2)
          map_add' := fun _ _ => by ext ⟨a, b⟩; simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun α _ => by ext ⟨a, b⟩; simp [Finset.mul_sum, mul_assoc] }
      have hemb_inj : Function.Injective emb6 := by
        rw [injective_iff_map_eq_zero]; intro C hC
        have hrow : ∀ a : Fin 3, ∑ i : Fin 3, (bRk i : Qudit 3) a • (C (i, 0) • y₀ + C (i, 1) • y₁) = 0 := fun a => by
          ext b; have h1 := congr_fun hC (a, b)
          simp only [emb6, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type, Fin.sum_univ_two,
            Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.zero_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one] at h1 ⊢
          rw [← h1]; refine Finset.sum_congr rfl fun i _ => by ring
        -- Since `bRk` is a basis of `ℂ³`, `∀ i, C (i, 0) • y₀ + C (i, 1) • y₁ = 0`!
        have hbRk_top : Rk0 = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hRk0_3]; simp [Qudit])
        have hcol_li : ∀ i : Fin 3, C (i, 0) • y₀ + C (i, 1) • y₁ = 0 := by
          intro i; ext b
          -- Project on `b`: `∑ i, (C (i, 0) * y₀ b + C (i, 1) * y₁ b) • (bRk i) = 0`!
          have hdep : ∑ i' : Fin 3, (C (i', 0) * y₀ b + C (i', 1) * y₁ b) • bRk i' = 0 := by
            apply Subtype.ext; ext a
            have h1 := congr_fun (hrow a) b
            simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
              Pi.add_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at h1 ⊢
            rw [← h1]; refine Finset.sum_congr rfl fun i' _ => by ring
          have hz := Fintype.linearIndependent_iff.mp bRk.linearIndependent _ hdep i
          simpa using hz
        ext ⟨i, j⟩
        have hz := Fintype.linearIndependent_iff.mp hy_li ![C (i, 0), C (i, 1)] (by rw [Fin.sum_univ_two]; exact hcol_li i)
        fin_cases j; exact hz 0; exact hz 1
      have hle_K : LinearMap.range emb6 ≤ opKerQ h' := by
        rintro _ ⟨C, rfl⟩
        apply hRk0_Y; rw [mem_tensorSubspace_iff_slices]; constructor
        · intro b
          have heq : (fun a => emb6 C (a, b)) = ∑ ij : Fin 3 × Fin 2, (C ij * (![y₀, y₁] ij.2) b) • (bRk ij.1 : Qudit 3) := by
            ext a; simp only [emb6, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            refine Finset.sum_congr rfl fun _ _ => by ring
          rw [heq]; exact Submodule.sum_mem _ fun ij _ => Rk0.smul_mem _ (bRk ij.1).2
        · intro a
          have heq : (fun b => emb6 C (a, b)) = ∑ ij : Fin 3 × Fin 2, (C ij * (bRk ij.1 : Qudit 3) a) • (![y₀, y₁] ij.2) := by
            ext b; simp only [emb6, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            refine Finset.sum_congr rfl fun _ _ => by ring
          rw [heq]; exact Submodule.sum_mem _ fun ij _ => Y.smul_mem _ (Submodule.subset_span ⟨ij.2, rfl⟩)
      have hdim6 := LinearMap.finrank_range_of_inj hemb_inj
      have hle4 := (Submodule.finrank_mono hle_K).trans hK'.le
      simp at hdim6; omega
    by_cases hRk0_2 : Module.finrank ℂ Rk0 = 2
    · -- `dim Rk0 = 2` and `dim Y = 2` inside `ℂ³` → `∃ w ≠ 0, w ∈ Rk0 ⊓ Y`, so `w ⊗ w ∈ opKerQ h'`!
      have hinf_pos : 0 < Module.finrank ℂ ↥(Rk0 ⊓ Y) := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq Rk0 Y
        have hle3 : Module.finrank ℂ ↥(Rk0 ⊔ Y) ≤ 3 := (Submodule.finrank_le _).trans (by simp [Qudit])
        omega
      have hinf_ne : Rk0 ⊓ Y ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hinf_pos; omega
      obtain ⟨w, ⟨hwR, hwY⟩, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
      have hww : tensorVecQ w w ∈ opKerQ h' := by
        apply hRk0_Y; rw [mem_tensorSubspace_iff_slices]; constructor
        · intro b; exact Rk0.smul_mem (w b) hwR |> fun hm => by convert hm using 1; ext a; simp [tensorVecQ]; ring
        · intro a; exact Y.smul_mem (w a) hwY |> fun hm => by convert hm using 1; ext b; simp [tensorVecQ]
      exact (prodStateQ_ff_all_geometries h' ⟨w, hw_ne, hww⟩).1
    · -- `dim Rk0 = 1`: `k₀ = u ⊗ v` (`u, v ≠ 0`) and `v ⊗ Y ≤ opKerQ h'`!
      have hRk0_1 : Module.finrank ℂ Rk0 = 1 := by omega
      have hRk0_ne : Rk0 ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hRk0_1; omega
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hRk0_ne
      have hRk0_eq : Submodule.span ℂ ({v} : Set (Qudit 3)) = Rk0 :=
        Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem))
          (by rw [finrank_span_singleton hv_ne, hRk0_1])
      have hk0_row : ∀ a : Fin 3, ∃ α : ℂ, (fun b => k₀ (a, b)) = α • v := fun a => by
        have hm : (fun b => k₀ (a, b)) ∈ Submodule.span ℂ ({v} : Set _) := hRk0_eq.symm ▸ Submodule.subset_span ⟨a, rfl⟩
        rw [Submodule.mem_span_singleton] at hm; rcases hm with ⟨α, hα⟩; exact ⟨α, hα.symm⟩
      choose u hu using hk0_row
      have hk0_uv : ∀ a b : Fin 3, k₀ (a, b) = u a * v b := fun a b => by
        simpa [Pi.smul_apply, smul_eq_mul] using congr_fun (hu a) b
      have hu_ne : u ≠ 0 := fun h0 => hk₀_ne (by ext ⟨a, b⟩; rw [hk0_uv, h0]; simp)
      have hvY_le : ∀ y ∈ Y, (fun p : Fin 3 × Fin 3 => v p.1 * y p.2) ∈ opKerQ h' := fun y hy => by
        apply hRk0_Y; rw [mem_tensorSubspace_iff_slices]; constructor
        · intro b; convert Rk0.smul_mem (y b) hv_mem using 1; ext a; simp; ring
        · intro a; convert Y.smul_mem (v a) hy using 1
      by_cases hvY : v ∈ Y
      · exact (prodStateQ_ff_all_geometries h' ⟨v, hv_ne, hvY_le v hvY⟩).1
      · by_cases huY : u ∈ Y
        · exact period2_prodState_imp_ff hu_ne hv_ne (by convert hk₀_mem using 1; ext ⟨a, b⟩; exact (hk0_uv a b).symm)
            (hvY_le u huY)
        · by_cases huv_dep : ∃ α : ℂ, u = α • v
          · rcases huv_dep with ⟨α, rfl⟩
            have hα : α ≠ 0 := fun h0 => hu_ne (by rw [h0, zero_smul])
            have hvv : tensorVecQ v v ∈ opKerQ h' := by
              have h1 := (opKerQ h').smul_mem α⁻¹ hk₀_mem
              convert h1 using 1; ext ⟨a, b⟩; simp [tensorVecQ, hk0_uv]; field_simp [hα]
            exact (prodStateQ_ff_all_geometries h' ⟨v, hv_ne, hvv⟩).1
          · -- `u, v ∉ Y` and `u, v` linearly independent: derive contradiction with `dim G_4 ≥ 4`!
            exfalso
            have huv_li : LinearIndependent ℂ ![u, v] := by
              rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
              by_cases hg0 : g 0 = 0
              · rw [hg0, zero_smul, zero_add] at hg
                have hg1 : g 1 = 0 := (smul_eq_zero.mp hg).resolve_right hv_ne
                intro i; fin_cases i; exact hg0; exact hg1
              · exfalso; apply huv_dep; refine ⟨-((g 0)⁻¹ * g 1), ?_⟩
                have h1 : g 0 • u = (-g 1) • v := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hg
                have h2 := congr_arg ((g 0)⁻¹ • ·) h1
                rw [smul_smul, inv_mul_cancel₀ hg0, one_smul, smul_smul] at h2
                rw [h2]; congr 1; ring
            -- Let `W := {x : Qudit 3 | x ⊗ u ∈ opKerQ h'}`. Show `dim W ≤ 1`!
            let W : Submodule ℂ (Qudit 3) :=
              { carrier := {x | (fun p : Fin 3 × Fin 3 => x p.1 * u p.2) ∈ opKerQ h'}
                add_mem' := fun {x₁ x₂} h1 h2 => by
                  change (fun p : Fin 3 × Fin 3 => (x₁ + x₂) p.1 * u p.2) ∈ opKerQ h'
                  have heq : (fun p : Fin 3 × Fin 3 => (x₁ + x₂) p.1 * u p.2) =
                      (fun p => x₁ p.1 * u p.2) + (fun p => x₂ p.1 * u p.2) := by ext ⟨a, b⟩; simp [add_mul]
                  rw [heq]; exact (opKerQ h').add_mem h1 h2
                zero_mem' := by
                  change (fun p : Fin 3 × Fin 3 => (0 : Qudit 3) p.1 * u p.2) ∈ opKerQ h'
                  convert (opKerQ h').zero_mem using 1; ext ⟨a, b⟩; simp
                smul_mem' := fun α {x} hx => by
                  change (fun p : Fin 3 × Fin 3 => (α • x) p.1 * u p.2) ∈ opKerQ h'
                  have heq : (fun p : Fin 3 × Fin 3 => (α • x) p.1 * u p.2) =
                      α • (fun p => x p.1 * u p.2) := by ext ⟨a, b⟩; simp; ring
                  rw [heq]; exact (opKerQ h').smul_mem α hx }
            have hW_le1 : Module.finrank ℂ W ≤ 1 := by
              by_contra hgt
              let bW := Module.finBasis ℂ W
              let w0 : Qudit 3 := (bW ⟨0, by omega⟩).val
              let w1 : Qudit 3 := (bW ⟨1, by omega⟩).val
              have hw01_li : LinearIndependent ℂ ![w0, w1] := by
                have h1 : LinearIndependent ℂ (fun i : Fin 2 => bW ⟨i.val, by omega⟩) :=
                  bW.linearIndependent.comp (fun i : Fin 2 => (⟨i.val, by omega⟩ : Fin _))
                    (fun _ _ e => Fin.ext (by simpa using congr_arg Fin.val e))
                have h2 := h1.map' W.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
                convert h2 using 1; funext i; fin_cases i <;> rfl
              -- The 4 tensors `w0 ⊗ u, w1 ⊗ u, v ⊗ y₀, v ⊗ y₁` are linearly independent in `opKerQ h'`,
              -- so they span `opKerQ h'`, yet `u ⊗ v` cannot lie in their span!
              let T4 : Fin 4 → TwoQudit 3 :=
                ![fun p => w0 p.1 * u p.2, fun p => w1 p.1 * u p.2,
                  fun p => v p.1 * y₀ p.2, fun p => v p.1 * y₁ p.2]
              have hT4_mem : ∀ i : Fin 4, T4 i ∈ opKerQ h' := fun i => by
                fin_cases i
                · exact (bW ⟨0, by omega⟩).2
                · exact (bW ⟨1, by omega⟩).2
                · exact hvY_le y₀ (Submodule.subset_span ⟨0, rfl⟩)
                · exact hvY_le y₁ (Submodule.subset_span ⟨1, rfl⟩)
              -- Pick functional `φY : Qudit 3 →ₗ ℂ` killing `Y` with `φY u = 1`!
              obtain ⟨Y', hY'⟩ := Submodule.exists_isCompl Y
              have hdimY' : Module.finrank ℂ Y' = 1 := by
                have hsum := Submodule.finrank_add_eq_of_isCompl hY'
                have h3' : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
                rw [h3', hY_dim] at hsum; omega
              let bY' : Module.Basis (Fin 1) ℂ Y' := Module.finBasisOfFinrankEq ℂ Y' hdimY'
              let φY : Qudit 3 →ₗ[ℂ] ℂ :=
                bY'.coord 0 ∘ₗ LinearMap.snd ℂ Y Y' ∘ₗ (Submodule.prodEquivOfIsCompl Y Y' hY').symm.toLinearMap
              have hφY_Y : ∀ y ∈ Y, φY y = 0 := fun y hy => by
                have h1 : (Submodule.prodEquivOfIsCompl Y Y' hY').symm y = (⟨y, hy⟩, 0) :=
                  (Submodule.prodEquivOfIsCompl Y Y' hY').injective (by rw [LinearEquiv.apply_symm_apply]; simp)
                change bY'.coord 0 ((LinearMap.snd ℂ Y Y') ((Submodule.prodEquivOfIsCompl Y Y' hY').symm y)) = 0
                rw [h1, LinearMap.snd_apply, map_zero]
              have hφY_u : φY u ≠ 0 := fun h0 => huY (by
                set pr := (Submodule.prodEquivOfIsCompl Y Y' hY').symm u
                have hsum : (pr.1 : Qudit 3) + (pr.2 : Qudit 3) = u := by
                  have := (Submodule.prodEquivOfIsCompl Y Y' hY').apply_symm_apply u; simpa [pr] using this
                have hp2 : pr.2 = 0 := by
                  have hr := (bY'.sum_repr pr.2).symm; rw [Fin.sum_univ_one] at hr
                  have : bY'.repr pr.2 0 = 0 := h0
                  rw [this, zero_smul] at hr; exact hr
                rw [hp2, Submodule.coe_zero, add_zero] at hsum; rw [← hsum]; exact pr.1.2)
              have hT4_li : LinearIndependent ℂ T4 := by
                rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_four] at hg
                -- Apply `φY` to second tensor factor: kills `v ⊗ y₀, v ⊗ y₁`, leaving `(g 0 • w0 + g 1 • w1) * φY u = 0`!
                have h1 : (φY u) • (g 0 • w0 + g 1 • w1) = 0 := by
                  ext a
                  have hsum : φY (fun b => (g 0 • T4 0 + g 1 • T4 1 + g 2 • T4 2 + g 3 • T4 3) (a, b)) = 0 := by
                    have hzero : (fun b => (g 0 • T4 0 + g 1 • T4 1 + g 2 • T4 2 + g 3 • T4 3) (a, b)) = 0 := by
                      ext b; exact congr_fun hg (a, b)
                    rw [hzero, map_zero]
                  have hexp : (fun b => (g 0 • T4 0 + g 1 • T4 1 + g 2 • T4 2 + g 3 • T4 3) (a, b)) =
                      (g 0 * w0 a + g 1 * w1 a) • u + (g 2 * v a) • y₀ + (g 3 * v a) • y₁ := by
                    ext b; simp [T4]; ring
                  rw [hexp, map_add, map_add, map_smul, map_smul, map_smul,
                    hφY_Y y₀ (Submodule.subset_span ⟨0, rfl⟩), hφY_Y y₁ (Submodule.subset_span ⟨1, rfl⟩)] at hsum
                  simp only [smul_eq_mul, mul_zero, add_zero, Pi.smul_apply, Pi.add_apply, Pi.zero_apply] at hsum ⊢
                  linear_combination hsum
                have hw_zero : g 0 • w0 + g 1 • w1 = 0 := (smul_eq_zero.mp h1).resolve_left hφY_u
                have hg01 := Fintype.linearIndependent_iff.mp hw01_li ![g 0, g 1] (by rw [Fin.sum_univ_two]; exact hw_zero)
                have hg0 : g 0 = 0 := hg01 0
                have hg1 : g 1 = 0 := hg01 1
                rw [hg0, hg1, zero_smul, zero_smul, zero_add, zero_add] at hg
                have hv_ex : ∃ a₀, v a₀ ≠ 0 := by by_contra hall; push Not at hall; exact hv_ne (funext hall)
                rcases hv_ex with ⟨a₀, ha₀⟩
                have hy_zero : g 2 • y₀ + g 3 • y₁ = 0 := by
                  ext b; have h2 := congr_fun hg (a₀, b)
                  simp only [T4, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
                    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h2 ⊢
                  exact mul_left_cancel₀ ha₀ (by linear_combination h2)
                have hg23 := Fintype.linearIndependent_iff.mp hy_li ![g 2, g 3] (by rw [Fin.sum_univ_two]; exact hy_zero)
                intro i; fin_cases i
                · exact hg01 0
                · exact hg01 1
                · exact hg23 0
                · exact hg23 1
              -- Therefore `span (range T4) = opKerQ h'`, so `k₀ = u ⊗ v ∈ span (range T4)`!
              have hspan_K : Submodule.span ℂ (Set.range T4) = opKerQ h' :=
                Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hT4_mem i))
                  (by rw [finrank_span_eq_card hT4_li, Fintype.card_fin, hK'])
              let bT4 : Module.Basis (Fin 4) ℂ (Submodule.span ℂ (Set.range T4)) := Module.Basis.span hT4_li
              have hk₀_sp : k₀ ∈ Submodule.span ℂ (Set.range T4) := hspan_K.symm ▸ hk₀_mem
              have hrep := (bT4.sum_repr ⟨k₀, hk₀_sp⟩).symm
              rw [Fin.sum_univ_four] at hrep
              let c0 := bT4.repr ⟨k₀, hk₀_sp⟩ 0; let c1 := bT4.repr ⟨k₀, hk₀_sp⟩ 1
              let c2 := bT4.repr ⟨k₀, hk₀_sp⟩ 2; let c3 := bT4.repr ⟨k₀, hk₀_sp⟩ 3
              have hk0_eq : ∀ a b : Fin 3, u a * v b =
                  (c0 * w0 a + c1 * w1 a) * u b + v a * (c2 * y₀ b + c3 * y₁ b) := fun a b => by
                have h1 := congr_fun (congr_arg Subtype.val hrep) (a, b)
                simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
                  smul_eq_mul, bT4, Module.Basis.span_apply, T4, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h1
                rw [← hk0_uv a b, h1]; dsimp only [c0, c1, c2, c3, bT4]; ring
              -- Pick linear functional `ψv : Qudit 3 →ₗ ℂ` with `ψv v = 0` and `ψv u = 1` (since `u, v` independent)!
              obtain ⟨V', hV'⟩ := Submodule.exists_isCompl (Submodule.span ℂ ({v} : Set (Qudit 3)))
              let projV' : Qudit 3 →ₗ[ℂ] V' :=
                LinearMap.snd ℂ _ V' ∘ₗ (Submodule.prodEquivOfIsCompl _ V' hV').symm.toLinearMap
              have hu_V' : projV' u ≠ 0 := by
                intro h0
                set pr := (Submodule.prodEquivOfIsCompl _ V' hV').symm u
                have hsum : (pr.1 : Qudit 3) + (pr.2 : Qudit 3) = u := by
                  have := (Submodule.prodEquivOfIsCompl _ V' hV').apply_symm_apply u; simpa [pr] using this
                have hp2 : pr.2 = 0 := h0
                rw [hp2, Submodule.coe_zero, add_zero] at hsum
                have hm : u ∈ Submodule.span ℂ ({v} : Set _) := hsum ▸ pr.1.2
                rw [Submodule.mem_span_singleton] at hm; rcases hm with ⟨α, hα⟩
                exact huv_dep ⟨α, hα.symm⟩
              let bV' := Module.finBasis ℂ V'
              have hex_idx : ∃ i₀, bV'.repr (projV' u) i₀ ≠ 0 := by
                by_contra hall; push Not at hall
                exact hu_V' (bV'.repr.injective (show bV'.repr (projV' u) = bV'.repr 0 by
                  rw [map_zero]; exact Finsupp.ext fun i => hall i))
              rcases hex_idx with ⟨i₀, hi₀⟩
              let ψv : Qudit 3 →ₗ[ℂ] ℂ := bV'.coord i₀ ∘ₗ projV'
              have hψv_v : ψv v = 0 := by
                have h1 : (Submodule.prodEquivOfIsCompl _ V' hV').symm v = (⟨v, Submodule.subset_span rfl⟩, 0) :=
                  (Submodule.prodEquivOfIsCompl _ V' hV').injective (by rw [LinearEquiv.apply_symm_apply]; simp)
                change bV'.coord i₀ ((LinearMap.snd ℂ _ V') ((Submodule.prodEquivOfIsCompl _ V' hV').symm v)) = 0
                rw [h1, LinearMap.snd_apply, map_zero]
              have hψv_u : ψv u ≠ 0 := hi₀
              -- Apply `ψv` to the first tensor factor of `hk0_eq`: gives `ψv u • v = (c0 * ψv w0 + c1 * ψv w1) • u`!
              have hvu_dep : (ψv u) • v = (c0 * ψv w0 + c1 * ψv w1) • u := by
                ext b
                have h1 : ψv (fun a => u a * v b) = ψv (fun a => (c0 * w0 a + c1 * w1 a) * u b + v a * (c2 * y₀ b + c3 * y₁ b)) := by
                  congr 1; ext a; exact hk0_eq a b
                have hlhs : (fun a => u a * v b) = v b • u := by ext a; simp [mul_comm]
                have hrhs : (fun a => (c0 * w0 a + c1 * w1 a) * u b + v a * (c2 * y₀ b + c3 * y₁ b)) =
                    (c0 * u b) • w0 + (c1 * u b) • w1 + (c2 * y₀ b + c3 * y₁ b) • v := by ext a; simp; ring
                rw [hlhs, hrhs, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hψv_v] at h1
                simp only [smul_eq_mul, mul_zero, add_zero, Pi.smul_apply] at h1 ⊢
                linear_combination h1
              have hdep : (-(c0 * ψv w0 + c1 * ψv w1)) • u + (ψv u) • v = 0 := by
                rw [hvu_dep, neg_smul, neg_add_cancel]
              exact hψv_u (Fintype.linearIndependent_iff.mp huv_li ![-(c0 * ψv w0 + c1 * ψv w1), ψv u]
                (by rw [Fin.sum_univ_two]; exact hdep) 1)
            -- Now pick `Φ₂ ∈ G_3 \ U_G` via complement `Uc` of `U` in `Fin 3 → ℂ`!
            obtain ⟨Uc, hUc⟩ := Submodule.exists_isCompl U
            have hdim_c : Module.finrank ℂ Uc = 1 := by
              have hsum := Submodule.finrank_add_eq_of_isCompl hUc
              have h3f : Module.finrank ℂ (Fin 3 → ℂ) = 3 := by simp
              rw [hU_dim, h3f] at hsum; omega
            let bUc : Module.Basis (Fin 1) ℂ Uc := Module.finBasisOfFinrankEq ℂ Uc hdim_c
            let Φ₂ : GroundSpace1DOpenQ h' 3 := toG3 (bUc 0).val
            have hbG3_li : LinearIndependent ℂ ![Φ₀, Φ₁, Φ₂] := by
              rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_three] at hg
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
                Matrix.tail_cons] at hg
              have hdepV : g 0 • (bU 0).val + g 1 • (bU 1).val + g 2 • (bUc 0).val = 0 := by
                apply toG3.injective
                simpa only [map_add, map_smul, map_zero] using hg
              have hmemU : g 0 • (bU 0).val + g 1 • (bU 1).val ∈ U :=
                U.add_mem (U.smul_mem _ (bU 0).2) (U.smul_mem _ (bU 1).2)
              have hmemC : g 2 • (bUc 0).val ∈ Uc := Uc.smul_mem _ (bUc 0).2
              have hzeroC : g 2 • (bUc 0).val = 0 := by
                have hin : g 2 • (bUc 0).val ∈ U ⊓ Uc :=
                  ⟨(eq_neg_of_add_eq_zero_right hdepV) ▸ U.neg_mem hmemU, hmemC⟩
                rwa [hUc.inf_eq_bot, Submodule.mem_bot] at hin
              have hg2 : g 2 = 0 :=
                Fintype.linearIndependent_iff.mp bUc.linearIndependent (fun _ => g 2) (by
                  rw [Fin.sum_univ_one]; exact Subtype.ext hzeroC) 0
              rw [hg2, zero_smul, add_zero] at hdepV
              have hg01 := Fintype.linearIndependent_iff.mp bU.linearIndependent ![g 0, g 1] (by
                rw [Fin.sum_univ_two]; exact Subtype.ext hdepV)
              intro i; fin_cases i; exact hg01 0; exact hg01 1; exact hg2
            let bG3 : Module.Basis (Fin 3) ℂ (GroundSpace1DOpenQ h' 3) :=
              basisOfLinearIndependentOfCardEqFinrank hbG3_li (by simp [h3'])
            -- Construct nonzero `f_vec : Qudit 3` orthogonal to `Y` (`∑ c, f_vec c * y₀ c = 0`, `∑ c, f_vec c * y₁ c = 0`)!
            obtain ⟨Y', hY'⟩ := Submodule.exists_isCompl Y
            have hdimY' : Module.finrank ℂ Y' = 1 := by
              have hsum := Submodule.finrank_add_eq_of_isCompl hY'
              have h3' : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
              rw [h3', hY_dim] at hsum; omega
            let bY' : Module.Basis (Fin 1) ℂ Y' := Module.finBasisOfFinrankEq ℂ Y' hdimY'
            let φY : Qudit 3 →ₗ[ℂ] ℂ :=
              bY'.coord 0 ∘ₗ LinearMap.snd ℂ Y Y' ∘ₗ (Submodule.prodEquivOfIsCompl Y Y' hY').symm.toLinearMap
            let f_vec : Qudit 3 := fun c => φY (Pi.single c 1)
            have hf_dot : ∀ y : Qudit 3, ∑ c : Fin 3, f_vec c * y c = φY y := fun y => by
              have hexp : y = ∑ c : Fin 3, y c • Pi.single c (1 : ℂ) := by ext c'; simp [Finset.sum_apply, Pi.single_apply]
              conv_rhs => rw [hexp, map_sum]
              refine Finset.sum_congr rfl fun c _ => by simp [f_vec, map_smul, mul_comm]
            have hf_y0 : ∑ c : Fin 3, f_vec c * y₀ c = 0 := by
              rw [hf_dot]
              have h1 : (Submodule.prodEquivOfIsCompl Y Y' hY').symm y₀ = (⟨y₀, Submodule.subset_span ⟨0, rfl⟩⟩, 0) :=
                (Submodule.prodEquivOfIsCompl Y Y' hY').injective (by rw [LinearEquiv.apply_symm_apply]; simp)
              change bY'.coord 0 ((LinearMap.snd ℂ Y Y') ((Submodule.prodEquivOfIsCompl Y Y' hY').symm y₀)) = 0
              rw [h1, LinearMap.snd_apply, map_zero]
            have hf_y1 : ∑ c : Fin 3, f_vec c * y₁ c = 0 := by
              rw [hf_dot]
              have h1 : (Submodule.prodEquivOfIsCompl Y Y' hY').symm y₁ = (⟨y₁, Submodule.subset_span ⟨1, rfl⟩⟩, 0) :=
                (Submodule.prodEquivOfIsCompl Y Y' hY').injective (by rw [LinearEquiv.apply_symm_apply]; simp)
              change bY'.coord 0 ((LinearMap.snd ℂ Y Y') ((Submodule.prodEquivOfIsCompl Y Y' hY').symm y₁)) = 0
              rw [h1, LinearMap.snd_apply, map_zero]
            have hf_ne : f_vec ≠ 0 := by
              intro h0
              have h1 := hf_dot (bY' 0).val
              rw [h0] at h1; simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h1
              have hpr : (Submodule.prodEquivOfIsCompl Y Y' hY').symm (bY' 0).val = (0, bY' 0) :=
                (Submodule.prodEquivOfIsCompl Y Y' hY').injective (by rw [LinearEquiv.apply_symm_apply]; simp)
              have h2 : φY (bY' 0).val = 1 := by
                change bY'.coord 0 ((LinearMap.snd ℂ Y Y') ((Submodule.prodEquivOfIsCompl Y Y' hY').symm (bY' 0).val)) = 1
                rw [hpr, LinearMap.snd_apply]; simp
              rw [h2] at h1; exact zero_ne_one h1
            -- Define `w := Φ₂(·, ·, f_vec) ∈ opKerQ h'`. Show `w ≠ 0` (since `dim sliceSpanL3 h' = 4`)!
            let w : TwoQudit 3 := fun p => ∑ c : Fin 3, f_vec c * Φ₂.val ![p.1, p.2, c]
            have hw_ne : w ≠ 0 := by
              intro hw0
              -- If `w = 0`, then `Φ₂(·, ·, 0), Φ₂(·, ·, 1), Φ₂(·, ·, 2)` are linearly dependent,
              -- so `sliceSpanL3 h' ≤ span {k₀, Φ₂(·, ·, c)}` has dim ≤ 3, contradicting `hKL4`!
              have hKL_le3 : Module.finrank ℂ (sliceSpanL3 h') ≤ 3 := by
                have hex_c : ∃ c₀ : Fin 3, f_vec c₀ ≠ 0 := by
                  by_contra hall; push Not at hall; exact hf_ne (funext hall)
                rcases hex_c with ⟨c₀, hc₀⟩
                let F3 : Finset (TwoQudit 3) :=
                  {k₀} ∪ (Finset.univ.erase c₀).image
                    (fun c : Fin 3 => (fun p : Fin 3 × Fin 3 => Φ₂.val ![p.1, p.2, c]))
                let S3 : Submodule ℂ (TwoQudit 3) := Submodule.span ℂ (F3 : Set (TwoQudit 3))
                have hΦ2_c0 : (fun p : Fin 3 × Fin 3 => Φ₂.val ![p.1, p.2, c₀]) ∈ S3 := by
                  have heq : (fun p : Fin 3 × Fin 3 => Φ₂.val ![p.1, p.2, c₀]) =
                      ∑ c ∈ Finset.univ.erase c₀, (-(f_vec c₀)⁻¹ * f_vec c) •
                        (fun p : Fin 3 × Fin 3 => Φ₂.val ![p.1, p.2, c]) := by
                    ext ⟨a, b⟩
                    have h1 := congr_fun hw0 (a, b)
                    simp only [w, Pi.zero_apply] at h1
                    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)] at h1
                    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                    have h2 : f_vec c₀ * Φ₂.val ![a, b, c₀] =
                        -(∑ c ∈ Finset.univ.erase c₀, f_vec c * Φ₂.val ![a, b, c]) :=
                      eq_neg_of_add_eq_zero_left h1
                    have h3 := congr_arg ((f_vec c₀)⁻¹ * ·) h2
                    rw [← mul_assoc, inv_mul_cancel₀ hc₀, one_mul, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib] at h3
                    rw [h3]; refine Finset.sum_congr rfl fun c _ => by ring
                  rw [heq]; refine Submodule.sum_mem _ fun c hc => Submodule.smul_mem _ _ ?_
                  refine Submodule.subset_span ?_
                  simp only [F3, Finset.coe_union, Finset.coe_singleton, Finset.coe_image, Set.mem_union,
                    Set.mem_image, Finset.mem_coe]
                  exact Or.inr ⟨c, hc, rfl⟩
                have hle_S3 : sliceSpanL3 h' ≤ S3 := by
                  rw [sliceSpanL3, Submodule.span_le]; rintro _ ⟨Φ, hΦ, c, rfl⟩
                  have hrep := (bG3.sum_repr ⟨Φ, hΦ⟩).symm; rw [Fin.sum_univ_three] at hrep
                  have hslice : (fun p : Fin 3 × Fin 3 => Φ ![p.1, p.2, c]) =
                      (bG3.repr ⟨Φ, hΦ⟩ 0 * y₀ c + bG3.repr ⟨Φ, hΦ⟩ 1 * y₁ c) • k₀ +
                      (bG3.repr ⟨Φ, hΦ⟩ 2) • (fun p : Fin 3 × Fin 3 => Φ₂.val ![p.1, p.2, c]) := by
                    ext ⟨a, b⟩
                    have h1 := congr_fun (congr_arg Subtype.val hrep) ![a, b, c]
                    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
                      smul_eq_mul, bG3, coe_basisOfLinearIndependentOfCardEqFinrank,
                      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
                      Matrix.tail_cons, hy₀ ![a, b, c], hy₁ ![a, b, c]] at h1 ⊢
                    linear_combination h1
                  rw [hslice]
                  refine S3.add_mem (S3.smul_mem _ (Submodule.subset_span (by simp [F3]))) (S3.smul_mem _ ?_)
                  by_cases hcc : c = c₀
                  · subst hcc; exact hΦ2_c0
                  · refine Submodule.subset_span ?_
                    simp only [F3, Finset.coe_union, Finset.coe_singleton, Finset.coe_image, Set.mem_union,
                      Set.mem_image, Finset.mem_coe]
                    exact Or.inr ⟨c, Finset.mem_erase.mpr ⟨hcc, Finset.mem_univ c⟩, rfl⟩
                have hcard : F3.card ≤ 3 := by
                  calc F3.card ≤ ({k₀} : Finset _).card + ((Finset.univ.erase c₀).image _).card := Finset.card_union_le _ _
                    _ ≤ 1 + (Finset.univ.erase c₀).card := Nat.add_le_add_left Finset.card_image_le 1
                    _ = 3 := by rw [Finset.card_erase_of_mem (Finset.mem_univ c₀)]; decide
                have hS3_le : Module.finrank ℂ S3 ≤ 3 :=
                  (finrank_span_le_card (F3 : Set (TwoQudit 3))).trans (by simpa using hcard)
                exact (Submodule.finrank_mono hle_S3).trans hS3_le
              omega
            -- Map `extractX2 : G_4 →ₗ Qudit 3` sending `Ψ` to its `Φ₂`-coefficient vector `x₂`!
            let extractX2 : GroundSpace1DOpenQ h' 4 →ₗ[ℂ] Qudit 3 :=
              { toFun := fun Ψ a => bG3.repr ⟨fun t => Ψ.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ.2 a⟩ 2
                map_add' := fun Ψ₁ Ψ₂ => by
                  ext a
                  have heq : (⟨fun t => (Ψ₁ + Ψ₂).val (Fin.cons a t), cons_mem_groundSpace1DOpenQ (Ψ₁ + Ψ₂).2 a⟩ : GroundSpace1DOpenQ h' 3) =
                      ⟨fun t => Ψ₁.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ₁.2 a⟩ +
                      ⟨fun t => Ψ₂.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ₂.2 a⟩ := by apply Subtype.ext; rfl
                  rw [heq, map_add]; rfl
                map_smul' := fun α Ψ => by
                  ext a
                  have heq : (⟨fun t => (α • Ψ).val (Fin.cons a t), cons_mem_groundSpace1DOpenQ (α • Ψ).2 a⟩ : GroundSpace1DOpenQ h' 3) =
                      α • ⟨fun t => Ψ.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ.2 a⟩ := by apply Subtype.ext; rfl
                  rw [heq, map_smul]; rfl }
            -- Step A: `finrank (ker extractX2) ≤ 2` (since every `Ψ ∈ ker extractX2` has `x₀, x₁ ∈ W` and `dim W ≤ 1`)!
            have hker_le2 : Module.finrank ℂ (LinearMap.ker extractX2) ≤ 2 := by
              -- Obtain dual vectors `d0, d1` for `y₀, y₁` and pick `b₀` with `v b₀ ≠ 0`.
              have hv_ex : ∃ b₀ : Fin 3, v b₀ ≠ 0 := by
                by_contra hall; push Not at hall; exact hv_ne (funext hall)
              rcases hv_ex with ⟨b₀, hb₀⟩
              let bY : Module.Basis (Fin 2) ℂ Y := Module.Basis.span hy_li
              let projY : Qudit 3 →ₗ[ℂ] Y :=
                LinearMap.fst ℂ Y Y' ∘ₗ (Submodule.prodEquivOfIsCompl Y Y' hY').symm.toLinearMap
              have hproj_id : ∀ y ∈ Y, (projY y : Qudit 3) = y := fun y hy => by
                have h1 : (Submodule.prodEquivOfIsCompl Y Y' hY').symm y = (⟨y, hy⟩, 0) :=
                  (Submodule.prodEquivOfIsCompl Y Y' hY').injective (by rw [LinearEquiv.apply_symm_apply]; simp)
                change ((LinearMap.fst ℂ Y Y') ((Submodule.prodEquivOfIsCompl Y Y' hY').symm y) : Qudit 3) = y
                rw [h1, LinearMap.fst_apply]
              let dY (i : Fin 2) : Qudit 3 := fun c => bY.coord i (projY (Pi.single c 1))
              have hdotY : ∀ i j : Fin 2, ∑ c : Fin 3, dY i c * (![y₀, y₁] j) c = if i = j then 1 else 0 := fun i j => by
                have hexp : (![y₀, y₁] j) = ∑ c : Fin 3, (![y₀, y₁] j) c • Pi.single c (1 : ℂ) := by
                  ext c'; simp [Finset.sum_apply, Pi.single_apply]
                have hlin : ∑ c : Fin 3, dY i c * (![y₀, y₁] j) c = bY.coord i (projY (![y₀, y₁] j)) := by
                  conv_rhs => rw [hexp, map_sum, map_sum]
                  simp only [dY, map_smul, smul_eq_mul, mul_comm]
                rw [hlin]
                have hjY : (![y₀, y₁] j) ∈ Y := Submodule.subset_span ⟨j, rfl⟩
                have hpy : projY (![y₀, y₁] j) = bY j := by
                  apply Subtype.ext; rw [hproj_id _ hjY]
                  change ![y₀, y₁] j = ((Module.Basis.span hy_li) j : Qudit 3)
                  rw [Module.Basis.span_apply]
                rw [hpy, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
              have hx_memW : ∀ (Ψ : LinearMap.ker extractX2) (i : Fin 2),
                  (fun a => bG3.repr ⟨fun t => Ψ.val.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ.val.2 a⟩ ⟨i.val, by omega⟩) ∈ W := by
                intro Ψ i
                show (fun p : Fin 3 × Fin 3 => bG3.repr ⟨fun t => Ψ.val.val (Fin.cons p.1 t), _⟩ ⟨i.val, by omega⟩ * u p.2) ∈ opKerQ h'
                -- Contract site 3 of `Ψ` with `dY i` and fix site 2 to `b₀`!
                have hsum_mem : (fun p : Fin 3 × Fin 3 => ∑ c : Fin 3, dY i c * Ψ.val.val ![p.1, p.2, b₀, c]) ∈ opKerQ h' := by
                  have heq : (fun p : Fin 3 × Fin 3 => ∑ c : Fin 3, dY i c * Ψ.val.val ![p.1, p.2, b₀, c]) =
                      ∑ c : Fin 3, dY i c • sliceQ Ψ.val.val 0 ⟨1, by decide⟩ ![b₀, b₀, b₀, c] := by
                    ext ⟨a, b⟩; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sliceQ]
                    refine Finset.sum_congr rfl fun c _ => ?_
                    have hset : setTwoQ ![b₀, b₀, b₀, c] 0 ⟨1, by decide⟩ a b = ![a, b, b₀, c] := by
                      funext k; fin_cases k <;> simp [setTwoQ]
                    rw [hset]
                  rw [heq]; refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_
                  exact (applyTwoSiteQ_eq_zero_iff h' (by decide : (0 : Fin 4) ≠ ⟨1, by decide⟩) Ψ.val.val).mp
                    (Ψ.val.2 0 (by decide)) ![b₀, b₀, b₀, c]
                have hval : (fun p : Fin 3 × Fin 3 => ∑ c : Fin 3, dY i c * Ψ.val.val ![p.1, p.2, b₀, c]) =
                    (v b₀) • (fun p : Fin 3 × Fin 3 =>
                      bG3.repr ⟨fun t => Ψ.val.val (Fin.cons p.1 t), cons_mem_groundSpace1DOpenQ Ψ.val.2 p.1⟩ ⟨i.val, by omega⟩ * u p.2) := by
                  ext ⟨a, b⟩
                  have hrep := (bG3.sum_repr ⟨fun t => Ψ.val.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ.val.2 a⟩).symm
                  rw [Fin.sum_univ_three] at hrep
                  have hx20 : bG3.repr ⟨fun t => Ψ.val.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ.val.2 a⟩ 2 = 0 :=
                    congr_fun Ψ.2 a
                  have hΨ_abc : ∀ c : Fin 3, Ψ.val.val ![a, b, b₀, c] =
                      (bG3.repr ⟨fun t => Ψ.val.val (Fin.cons a t), _⟩ 0 * y₀ c +
                       bG3.repr ⟨fun t => Ψ.val.val (Fin.cons a t), _⟩ 1 * y₁ c) * (u b * v b₀) := fun c => by
                    have h1 := congr_fun (congr_arg Subtype.val hrep) ![b, b₀, c]
                    have hcons : Fin.cons (α := fun _ => Fin 3) a ![b, b₀, c] = ![a, b, b₀, c] := by funext k; fin_cases k <;> rfl
                    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
                      smul_eq_mul, hcons, hx20, zero_mul, add_zero, bG3, coe_basisOfLinearIndependentOfCardEqFinrank,
                      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
                      Matrix.tail_cons, hy₀ ![b, b₀, c], hy₁ ![b, b₀, c], hk0_uv] at h1
                    linear_combination h1
                  simp_rw [hΨ_abc]
                  have hsplit : ∑ c : Fin 3, dY i c * ((bG3.repr ⟨fun t => Ψ.val.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ.val.2 a⟩ 0 * y₀ c +
                        bG3.repr ⟨fun t => Ψ.val.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ.val.2 a⟩ 1 * y₁ c) * (u b * v b₀)) =
                      (bG3.repr ⟨fun t => Ψ.val.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ.val.2 a⟩ 0 * (∑ c : Fin 3, dY i c * (![y₀, y₁] 0) c) +
                       bG3.repr ⟨fun t => Ψ.val.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ.val.2 a⟩ 1 * (∑ c : Fin 3, dY i c * (![y₀, y₁] 1) c)) * (u b * v b₀) := by
                    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Matrix.cons_val_zero, Matrix.cons_val_one]
                    refine Finset.sum_congr rfl fun c _ => by ring
                  rw [hsplit, hdotY i 0, hdotY i 1]
                  fin_cases i <;> simp <;> ring
                rw [hval] at hsum_mem
                have hinv := (opKerQ h').smul_mem (v b₀)⁻¹ hsum_mem
                rwa [smul_smul, inv_mul_cancel₀ hb₀, one_smul] at hinv
              let embW : LinearMap.ker extractX2 →ₗ[ℂ] W × W :=
                { toFun := fun Ψ => (⟨_, hx_memW Ψ 0⟩, ⟨_, hx_memW Ψ 1⟩)
                  map_add' := fun Ψ₁ Ψ₂ => by
                    apply Prod.ext <;> apply Subtype.ext <;> ext a
                    · have heq : (⟨fun t => (Ψ₁ + Ψ₂).val.val (Fin.cons a t),
                            cons_mem_groundSpace1DOpenQ (Ψ₁ + Ψ₂).val.2 a⟩ : GroundSpace1DOpenQ h' 3) =
                          ⟨fun t => Ψ₁.val.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ₁.val.2 a⟩ +
                          ⟨fun t => Ψ₂.val.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ₂.val.2 a⟩ := by
                        apply Subtype.ext; rfl
                      change bG3.repr _ 0 = bG3.repr _ 0 + bG3.repr _ 0; rw [heq, map_add]; rfl
                    · have heq : (⟨fun t => (Ψ₁ + Ψ₂).val.val (Fin.cons a t),
                            cons_mem_groundSpace1DOpenQ (Ψ₁ + Ψ₂).val.2 a⟩ : GroundSpace1DOpenQ h' 3) =
                          ⟨fun t => Ψ₁.val.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ₁.val.2 a⟩ +
                          ⟨fun t => Ψ₂.val.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ₂.val.2 a⟩ := by
                        apply Subtype.ext; rfl
                      change bG3.repr _ 1 = bG3.repr _ 1 + bG3.repr _ 1; rw [heq, map_add]; rfl
                  map_smul' := fun α Ψ => by
                    apply Prod.ext <;> apply Subtype.ext <;> ext a
                    · have heq : (⟨fun t => (α • Ψ).val.val (Fin.cons a t),
                            cons_mem_groundSpace1DOpenQ (α • Ψ).val.2 a⟩ : GroundSpace1DOpenQ h' 3) =
                          α • ⟨fun t => Ψ.val.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ.val.2 a⟩ := by
                        apply Subtype.ext; rfl
                      change bG3.repr _ 0 = α * bG3.repr _ 0; rw [heq, map_smul]; rfl
                    · have heq : (⟨fun t => (α • Ψ).val.val (Fin.cons a t),
                            cons_mem_groundSpace1DOpenQ (α • Ψ).val.2 a⟩ : GroundSpace1DOpenQ h' 3) =
                          α • ⟨fun t => Ψ.val.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ.val.2 a⟩ := by
                        apply Subtype.ext; rfl
                      change bG3.repr _ 1 = α * bG3.repr _ 1; rw [heq, map_smul]; rfl }
              have hembW_inj : Function.Injective embW := by
                rw [injective_iff_map_eq_zero]; intro Ψ h0
                apply Subtype.ext; apply Subtype.ext; ext s
                have hrep := (bG3.sum_repr ⟨fun t => Ψ.val.val (Fin.cons (s 0) t), cons_mem_groundSpace1DOpenQ Ψ.val.2 (s 0)⟩).symm
                rw [Fin.sum_univ_three] at hrep
                have hx0 : bG3.repr ⟨fun t => Ψ.val.val (Fin.cons (s 0) t), _⟩ 0 = 0 :=
                  congr_fun (congr_arg (fun z : W × W => z.1.val) h0) (s 0)
                have hx1 : bG3.repr ⟨fun t => Ψ.val.val (Fin.cons (s 0) t), _⟩ 1 = 0 :=
                  congr_fun (congr_arg (fun z : W × W => z.2.val) h0) (s 0)
                have hx2 : bG3.repr ⟨fun t => Ψ.val.val (Fin.cons (s 0) t), _⟩ 2 = 0 := congr_fun Ψ.2 (s 0)
                have h1 := congr_fun (congr_arg Subtype.val hrep) (Fin.tail s)
                simp only [Fin.cons_self_tail, hx0, hx1, hx2, zero_smul, add_zero, Submodule.coe_zero, Pi.zero_apply] at h1
                exact h1
              have hle := LinearMap.finrank_le_finrank_of_injective hembW_inj
              rw [Module.finrank_prod] at hle; omega
            -- Step B: `range extractX2 ≤ S₂ := {x | x ⊗ w ∈ G_3}` has dim `≥ 4 - 2 = 2`!
            have hrange_ge2 : 2 ≤ Module.finrank ℂ (LinearMap.range extractX2) := by
              have hrn := LinearMap.finrank_range_add_finrank_ker extractX2; omega
            let tenW : LinearMap.range extractX2 →ₗ[ℂ] GroundSpace1DOpenQ h' 3 :=
              { toFun := fun x => ⟨fun s => x.val (s 0) * w (s 1, s 2), by
                  rcases x.2 with ⟨Ψ, hΨ_eq⟩
                  have heq : (fun s : Fin 3 → Fin 3 => x.val (s 0) * w (s 1, s 2)) =
                      ∑ c : Fin 3, f_vec c • (fun s : Fin 3 → Fin 3 => Ψ.val (Fin.snoc s c)) := by
                    ext s
                    have hrep := (bG3.sum_repr ⟨fun t => Ψ.val (Fin.cons (s 0) t), cons_mem_groundSpace1DOpenQ Ψ.2 (s 0)⟩).symm
                    rw [Fin.sum_univ_three] at hrep
                    have hterm : ∀ c : Fin 3, Ψ.val (Fin.snoc s c) =
                        bG3.repr ⟨fun t => Ψ.val (Fin.cons (s 0) t), _⟩ 0 * (k₀ (s 1, s 2) * y₀ c) +
                        bG3.repr ⟨fun t => Ψ.val (Fin.cons (s 0) t), _⟩ 1 * (k₀ (s 1, s 2) * y₁ c) +
                        x.val (s 0) * Φ₂.val ![s 1, s 2, c] := fun c => by
                      have h1 := congr_fun (congr_arg Subtype.val hrep) ![s 1, s 2, c]
                      have hcons : Fin.cons (α := fun _ => Fin 3) (s 0) ![s 1, s 2, c] = Fin.snoc s c := by
                        funext k; fin_cases k <;> rfl
                      have hx2 : bG3.repr ⟨fun t => Ψ.val (Fin.cons (s 0) t), _⟩ 2 = x.val (s 0) :=
                        congr_fun hΨ_eq (s 0)
                      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
                        smul_eq_mul, hcons, hx2, bG3, coe_basisOfLinearIndependentOfCardEqFinrank,
                        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
                        Matrix.tail_cons, hy₀ ![s 1, s 2, c], hy₁ ![s 1, s 2, c]] at h1
                      exact h1
                    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hterm, w, Finset.mul_sum]
                    have hsplit : ∑ c : Fin 3, f_vec c * (
                          bG3.repr ⟨fun t => Ψ.val (Fin.cons (s 0) t), cons_mem_groundSpace1DOpenQ Ψ.2 (s 0)⟩ 0 * (k₀ (s 1, s 2) * y₀ c) +
                          bG3.repr ⟨fun t => Ψ.val (Fin.cons (s 0) t), cons_mem_groundSpace1DOpenQ Ψ.2 (s 0)⟩ 1 * (k₀ (s 1, s 2) * y₁ c) +
                          x.val (s 0) * Φ₂.val ![s 1, s 2, c]) =
                        bG3.repr ⟨fun t => Ψ.val (Fin.cons (s 0) t), cons_mem_groundSpace1DOpenQ Ψ.2 (s 0)⟩ 0 * k₀ (s 1, s 2) * (∑ c : Fin 3, f_vec c * y₀ c) +
                        bG3.repr ⟨fun t => Ψ.val (Fin.cons (s 0) t), cons_mem_groundSpace1DOpenQ Ψ.2 (s 0)⟩ 1 * k₀ (s 1, s 2) * (∑ c : Fin 3, f_vec c * y₁ c) +
                        ∑ c : Fin 3, x.val (s 0) * (f_vec c * Φ₂.val ![s 1, s 2, c]) := by
                      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
                      refine Finset.sum_congr rfl fun c _ => by ring
                    rw [hsplit, hf_y0, hf_y1]; simp
                  rw [heq]; exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (snoc_mem_groundSpace1DOpenQ Ψ.2 c)⟩
                map_add' := fun _ _ => by apply Subtype.ext; ext s; simp [add_mul]
                map_smul' := fun _ _ => by apply Subtype.ext; ext s; simp [mul_assoc] }
            have htenW_inj : Function.Injective tenW := by
              rw [injective_iff_map_eq_zero]; intro x hx
              have hex_w : ∃ p : Fin 3 × Fin 3, w p ≠ 0 := by
                by_contra hall; push Not at hall; exact hw_ne (funext hall)
              rcases hex_w with ⟨⟨b, c⟩, hbc⟩
              apply Subtype.ext; ext a
              have h1 := congr_fun (congr_arg Subtype.val hx) ![a, b, c]
              exact (mul_eq_zero.mp h1).resolve_right hbc
            let S2_G : Submodule ℂ (GroundSpace1DOpenQ h' 3) := LinearMap.range tenW
            have hS2G_ge2 : 2 ≤ Module.finrank ℂ S2_G := by
              rw [LinearMap.finrank_range_of_inj htenW_inj]; exact hrange_ge2
            -- `S2_G ⊓ U_G ≠ ⊥` inside dim-3 `G_3`, forcing `w = c • (v ⊗ y)` and `dim sliceSpanL3 h' ≤ 2 < 4`!
            have hinf_pos : 0 < Module.finrank ℂ ↥(S2_G ⊓ U_G) := by
              have hsum := Submodule.finrank_sup_add_finrank_inf_eq S2_G U_G
              have hle3 : Module.finrank ℂ ↥(S2_G ⊔ U_G) ≤ 3 := (Submodule.finrank_le _).trans h3'.le
              omega
            have hinf_ne : S2_G ⊓ U_G ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hinf_pos; omega
            obtain ⟨Θ, ⟨⟨x₀, hx₀_eq⟩, hΘ_UG⟩, hΘ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
            obtain ⟨y, hy⟩ := hUG_fac Θ hΘ_UG
            have hx₀_ne : x₀.val ≠ 0 := fun h0 => hΘ_ne (by
              rw [← hx₀_eq]; apply Subtype.ext; ext s; simp [tenW, h0])
            have hex_a₀ : ∃ a₀ : Fin 3, x₀.val a₀ ≠ 0 := by
              by_contra hall; push Not at hall; exact hx₀_ne (funext hall)
            rcases hex_a₀ with ⟨a₀, ha₀⟩
            have hw_eq : ∀ b c : Fin 3, w (b, c) = ((x₀.val a₀)⁻¹ * u a₀) * (v b * y c) := fun b c => by
              have h1 := congr_fun (congr_arg Subtype.val hx₀_eq) ![a₀, b, c]
              rw [hy ![a₀, b, c]] at h1
              change x₀.val a₀ * w (b, c) = k₀ (a₀, b) * y c at h1
              rw [hk0_uv a₀ b] at h1
              field_simp [ha₀]; linear_combination h1
            -- Also `S2_G ⊔ U_G = ⊤` (since `dim S2_G ≥ 2` and `U_G` has dim 2; if `S2_G = U_G`, then `∀ x ∈ range extractX2, x ⊗ w ∈ U_G`,
            -- forcing `x ∝ u`, so `dim range extractX2 ≤ 1`, contradiction!)!
            have hnot_le : ¬ (S2_G ≤ U_G) := by
              intro hle
              -- Every `x ∈ range extractX2` has `x ⊗ w ∈ U_G`, so `x ⊗ w = u ⊗ (v ⊗ y_x)`, hence `x ∈ span {u}`!
              have hsub : LinearMap.range extractX2 ≤ Submodule.span ℂ ({u} : Set (Qudit 3)) := by
                intro x hx
                obtain ⟨yx, hyx⟩ := hUG_fac (tenW ⟨x, hx⟩) (hle ⟨⟨x, hx⟩, rfl⟩)
                have hex_w : ∃ b c : Fin 3, w (b, c) ≠ 0 := by
                  by_contra hall; push Not at hall; exact hw_ne (by ext ⟨b, c⟩; exact hall b c)
                rcases hex_w with ⟨b, c, hbc⟩
                rw [Submodule.mem_span_singleton]
                refine ⟨(w (b, c))⁻¹ * (v b * yx c), ?_⟩
                ext a
                have h1 := hyx ![a, b, c]
                change x a * w (b, c) = k₀ (a, b) * yx c at h1
                rw [hk0_uv a b] at h1
                simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hbc]; linear_combination h1.symm
              have hle1 := (Submodule.finrank_mono hsub).trans (finrank_span_singleton hu_ne).le
              omega
            have hsup_top : S2_G ⊔ U_G = ⊤ := by
              apply Submodule.eq_of_le_of_finrank_le le_top
              have hlt : Module.finrank ℂ U_G < Module.finrank ℂ ↥(S2_G ⊔ U_G) := by
                apply Submodule.finrank_lt_finrank_of_lt
                exact lt_of_le_of_ne le_sup_right (fun heq => hnot_le (heq ▸ le_sup_left))
              rw [finrank_top, h3']; omega
            -- Now EVERY `Φ ∈ G_3 = S2_G ⊔ U_G` has ALL its `(0, 1)`-slices in `span {u ⊗ v, x₁ ⊗ v, x₂ ⊗ v}`
            -- — i.e., `tensorSubspace ⊤ (span {v})` (dim 3!), contradicting `dim sliceSpanL3 h' = 4`!
            have hKL_le3 : sliceSpanL3 h' ≤ tensorSubspace ⊤ (Submodule.span ℂ ({v} : Set (Qudit 3))) := by
              rw [sliceSpanL3, Submodule.span_le]; rintro _ ⟨Φ, hΦ, c, rfl⟩
              have hmem : (⟨Φ, hΦ⟩ : GroundSpace1DOpenQ h' 3) ∈ S2_G ⊔ U_G := by rw [hsup_top]; trivial
              rcases Submodule.mem_sup.mp hmem with ⟨Θ1, ⟨x, rfl⟩, Θ2, hΘ2, hsum⟩
              obtain ⟨y2, hy2⟩ := hUG_fac Θ2 hΘ2
              change (fun p : Fin 3 × Fin 3 => Φ ![p.1, p.2, c]) ∈ tensorSubspace ⊤ (Submodule.span ℂ ({v} : Set (Qudit 3)))
              rw [mem_tensorSubspace_iff_slices]; refine ⟨fun _ => trivial, fun a => ?_⟩
              rw [Submodule.mem_span_singleton]
              refine ⟨x.val a * ((x₀.val a₀)⁻¹ * u a₀) * y c + u a * y2 c, ?_⟩
              ext b
              have h1 := congr_fun (congr_arg Subtype.val hsum) ![a, b, c]
              simp only [Submodule.coe_add, Pi.add_apply, tenW, LinearMap.coe_mk, AddHom.coe_mk,
                hy2 ![a, b, c], Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.head_cons, Matrix.tail_cons, hw_eq b c, hk0_uv a b, Pi.smul_apply, smul_eq_mul] at h1 ⊢
              linear_combination h1
            have hdim_tv : Module.finrank ℂ (tensorSubspace (⊤ : Submodule ℂ (Qudit 3))
                (Submodule.span ℂ ({v} : Set (Qudit 3)))) ≤ 3 := by
              let embV : Qudit 3 →ₗ[ℂ] TwoQudit 3 :=
                { toFun := fun x p => x p.1 * v p.2
                  map_add' := fun _ _ => by ext ⟨a, b⟩; simp [add_mul]
                  map_smul' := fun _ _ => by ext ⟨a, b⟩; simp [mul_assoc] }
              have hle : tensorSubspace ⊤ (Submodule.span ℂ ({v} : Set (Qudit 3))) ≤ LinearMap.range embV := by
                intro N hN; rw [mem_tensorSubspace_iff_slices] at hN
                choose g hg using fun a => Submodule.mem_span_singleton.mp (hN.2 a)
                refine ⟨g, ?_⟩; ext ⟨a, b⟩
                simpa [embV, Pi.smul_apply, smul_eq_mul] using congr_fun (hg a) b
              exact (Submodule.finrank_mono hle).trans ((LinearMap.finrank_range_le embV).trans (by simp [Qudit]))
            have hle3 := (Submodule.finrank_mono hKL_le3).trans hdim_tv
            omega
  -- Now dispatch on whether `dim sliceSpanL3 h = 4`, `dim sliceSpanR3 h = 4`, or both `≤ 3`!
  have hKL_le4 : Module.finrank ℂ (sliceSpanL3 h) ≤ 4 :=
    (Submodule.finrank_mono (sliceSpanL3_le_opKerQ h)).trans hdimK.le
  have hKR_le4 : Module.finrank ℂ (sliceSpanR3 h) ≤ 4 :=
    (Submodule.finrank_mono (sliceSpanR3_le_opKerQ h)).trans hdimK.le
  by_cases hKL4 : Module.finrank ℂ (sliceSpanL3 h) = 4
  · exact hfull_side h hdimK hdim3 hdim4 hKL4
  · by_cases hKR4 : Module.finrank ℂ (sliceSpanR3 h) = 4
    · -- Pass to `revOp h` (where `sliceSpanL3 (revOp h)` has dim 4)!
      let swapMap : TwoQudit 3 ≃ₗ[ℂ] TwoQudit 3 :=
        { toFun := fun M p => M (p.2, p.1), invFun := fun M p => M (p.2, p.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl,
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hmap : (sliceSpanR3 h).map swapMap.toLinearMap ≤ sliceSpanL3 (revOp h) := by
        rw [sliceSpanR3, Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨Φ, hΦ, a, rfl⟩, rfl⟩
        refine Submodule.subset_span ⟨_, rev_mem_gs_c hΦ, a, ?_⟩
        ext ⟨b, c⟩
        change (fun p : Fin 3 × Fin 3 => Φ ![a, p.1, p.2]) (c, b) = Φ (fun i => ![b, c, a] i.rev)
        dsimp only; congr 1; funext k; fin_cases k <;> rfl
      have hKL_rev_le : Module.finrank ℂ (sliceSpanL3 (revOp h)) ≤ 4 :=
        (Submodule.finrank_mono (sliceSpanL3_le_opKerQ (revOp h))).trans (by rw [finrank_opKerQ_revOp_c, hdimK])
      have hKL_rev_ge : 4 ≤ Module.finrank ℂ (sliceSpanL3 (revOp h)) := by
        have h1 := (Submodule.equivMapOfInjective swapMap.toLinearMap swapMap.injective
          (sliceSpanR3 h)).finrank_eq
        rw [hKR4] at h1; exact h1.le.trans (Submodule.finrank_mono hmap)
      have hff_rev := hfull_side (revOp h) (by rw [finrank_opKerQ_revOp_c, hdimK])
        (by rw [finrank_gs_revOp_c, hdim3]) (by rw [finrank_gs_revOp_c]; exact hdim4) (by omega)
      intro L; exact (isFF1DOpenQ_revOp_iff h L).mp (hff_rev L)
    · exact subkernel_trap_dim3_ff h (by rw [hdim3]) (by omega) (by omega) hff

/-! ### Part 3: Branch 3B — Compression-Space & `so₃` Elimination at `(g_2 = 4, g_3 = 3, g_4 = 3)` -/

set_option maxHeartbeats 800000 in
/-- **Compression-Space Elimination at `(dim K = 4, g_3 = 3, g_4 = 3)`**:
    If `dim opKerQ h = 4`, `dim G_3(h) = 3`, `dim G_4(h) = 3`, and `algMulL 3` is a `(2, 1)`-compression
    space (i.e., `∃ U ≤ A_3` of dim `2` and `w ∈ A_4` with `∀ z, ∀ u ∈ U, L_z u ∈ span {w}`),
    then `∀ L, IsFF1DOpenQ h L`! -/
theorem qutrit_dimK_four_g3_three_comp_ff (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 4)
    (hdim3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 3)
    (hdim4 : Module.finrank ℂ (GroundSpace1DOpenQ h 4) = 3)
    (U : Submodule ℂ (QuadAlg (rowSpaceQ h) 3)) (hdimU : Module.finrank ℂ U = 2)
    (w : QuadAlg (rowSpaceQ h) 4)
    (hcomp : ∀ z : Qudit 3, ∀ u ∈ U, algMulL (rowSpaceQ h) 3 z u ∈ Submodule.span ℂ ({w} : Set _)) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  classical
  let R := rowSpaceQ h
  -- Dualize: `H := { Ψ ∈ G_4 : ⟨w, Ψ⟩ = 0 }` has `dim H ≥ 2`, and `U^⊥ ≤ G_3` has `dim = 1`!
  obtain ⟨w_rep, hw_rep⟩ := Submodule.mkQ_surjective (QuadIdeal R 4) w
  let evalW : GroundSpace1DOpenQ h 4 →ₗ[ℂ] ℂ :=
    { toFun := fun Ψ => w_rep ⬝ᵥ Ψ.val
      map_add' := fun _ _ => by simp [dotProduct_add]
      map_smul' := fun _ _ => by simp [dotProduct_smul] }
  let H : Submodule ℂ (GroundSpace1DOpenQ h 4) := LinearMap.ker evalW
  have hdimH : 2 ≤ Module.finrank ℂ H := by
    have hrn := LinearMap.finrank_range_add_finrank_ker evalW
    have hle1 : Module.finrank ℂ (LinearMap.range evalW) ≤ 1 := (Submodule.finrank_le _).trans (by simp)
    change 2 ≤ Module.finrank ℂ (LinearMap.ker evalW); omega
  -- `U^⊥ := { Φ ∈ G_3 : ∀ u ∈ U, ⟨u, Φ⟩ = 0 }` has `dim U^⊥ = 1`!
  let bU : Module.Basis (Fin 2) ℂ U := Module.finBasisOfFinrankEq ℂ U hdimU
  let uRep (i : Fin 2) : QState 3 (Fin 3) :=
    Classical.choose (Submodule.mkQ_surjective (QuadIdeal R 3) (bU i).val)
  have huRep : ∀ i : Fin 2, (QuadIdeal R 3).mkQ (uRep i) = (bU i).val := fun i =>
    Classical.choose_spec (Submodule.mkQ_surjective (QuadIdeal R 3) (bU i).val)
  let evalU : GroundSpace1DOpenQ h 3 →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun Φ i => uRep i ⬝ᵥ Φ.val
      map_add' := fun _ _ => by ext i; simp [dotProduct_add]
      map_smul' := fun _ _ => by ext i; simp [dotProduct_smul] }
  -- `evalU` is surjective (since `bU 0, bU 1` are linearly independent in `A_3 = G_3^*`), so `dim ker evalU = 1`!
  have hevalU_surj : Function.Surjective evalU := by
    rw [← LinearMap.range_eq_top]; by_contra hne
    have hlt : Module.finrank ℂ (LinearMap.range evalU) < 2 := by
      have h1 := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
      rw [finrank_top] at h1; simpa using h1
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range evalU)
    have hdimC_pos : 0 < Module.finrank ℂ C := by
      have hsum := Submodule.finrank_add_eq_of_isCompl hC; simp at hsum; omega
    have hC_ne : C ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hdimC_pos; omega
    obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
    -- Build functional `φ : (Fin 2 → ℂ) →ₗ ℂ` vanishing on `range evalU` with `φ c ≠ 0`!
    let projC : (Fin 2 → ℂ) →ₗ[ℂ] C :=
      LinearMap.snd ℂ _ C ∘ₗ (Submodule.prodEquivOfIsCompl _ C hC).symm.toLinearMap
    let bC := Module.finBasis ℂ C
    have hex_j : ∃ j, bC.repr ⟨c, hc_mem⟩ j ≠ 0 := by
      by_contra hall; push Not at hall
      have hcz : (⟨c, hc_mem⟩ : C) = 0 := bC.repr.injective (by ext j; rw [map_zero]; exact hall j)
      exact hc_ne (congr_arg Subtype.val hcz)
    rcases hex_j with ⟨j, hj⟩
    let φ : (Fin 2 → ℂ) →ₗ[ℂ] ℂ := bC.coord j ∘ₗ projC
    let g : Fin 2 → ℂ := fun i => φ (Pi.single i 1)
    have hg_ne : g ≠ 0 := by
      intro h0; apply hj
      have hc_eq : c = ∑ i : Fin 2, c i • Pi.single i (1 : ℂ) := by ext i'; simp [Finset.sum_apply, Pi.single_apply]
      have hφc : φ c = 0 := by
        conv_lhs => rw [hc_eq, map_sum]
        refine Finset.sum_eq_zero fun i _ => by rw [map_smul, show φ (Pi.single i 1) = 0 from congr_fun h0 i, smul_zero]
      have hpr : (Submodule.prodEquivOfIsCompl _ C hC).symm c = (0, ⟨c, hc_mem⟩) :=
        (Submodule.prodEquivOfIsCompl _ C hC).injective (by rw [LinearEquiv.apply_symm_apply]; simp)
      have hφc' : φ c = bC.repr ⟨c, hc_mem⟩ j := by
        change bC.coord j ((LinearMap.snd ℂ _ C) ((Submodule.prodEquivOfIsCompl _ C hC).symm c)) = _
        rw [hpr, LinearMap.snd_apply, Module.Basis.coord_apply]
      rw [hφc'] at hφc; exact hφc
    have hmem_ideal : g 0 • uRep 0 + g 1 • uRep 1 ∈ QuadIdeal R 3 := by
      by_contra hnm
      obtain ⟨Φ, hΦ, hdot⟩ := exists_groundState_dot_ne_zero h hnm
      apply hdot
      have hφ0 : φ (evalU ⟨Φ, hΦ⟩) = 0 := by
        have hpr : (Submodule.prodEquivOfIsCompl _ C hC).symm (evalU ⟨Φ, hΦ⟩) = (⟨evalU ⟨Φ, hΦ⟩, ⟨⟨Φ, hΦ⟩, rfl⟩⟩, 0) :=
          (Submodule.prodEquivOfIsCompl _ C hC).injective (by rw [LinearEquiv.apply_symm_apply]; simp)
        change bC.coord j ((LinearMap.snd ℂ _ C) ((Submodule.prodEquivOfIsCompl _ C hC).symm (evalU ⟨Φ, hΦ⟩))) = 0
        rw [hpr, LinearMap.snd_apply, map_zero]
      have hexp : evalU ⟨Φ, hΦ⟩ = (uRep 0 ⬝ᵥ Φ) • Pi.single 0 (1 : ℂ) + (uRep 1 ⬝ᵥ Φ) • Pi.single 1 (1 : ℂ) := by
        ext i; fin_cases i <;> simp [evalU]
      rw [hexp, map_add, map_smul, map_smul] at hφ0
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at hφ0 ⊢
      linear_combination hφ0
    have hdep : g 0 • bU 0 + g 1 • bU 1 = 0 := by
      apply Subtype.ext
      have h0 : (QuadIdeal R 3).mkQ (g 0 • uRep 0 + g 1 • uRep 1) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr hmem_ideal
      rw [map_add, map_smul, map_smul, huRep 0, huRep 1] at h0; exact h0
    exact hg_ne (funext (Fintype.linearIndependent_iff.mp bU.linearIndependent g (by rw [Fin.sum_univ_two]; exact hdep)))
  have hdim_kerU : Module.finrank ℂ (LinearMap.ker evalU) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker evalU
    rw [LinearMap.range_eq_top.mpr hevalU_surj, finrank_top, hdim3] at hrn
    have h2 : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by simp
    omega
  have hkerU_ne : LinearMap.ker evalU ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hdim_kerU; omega
  obtain ⟨Φ₀, hΦ₀_ker, hΦ₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerU_ne
  have hkerU_eq : Submodule.span ℂ ({Φ₀} : Set (GroundSpace1DOpenQ h 3)) = LinearMap.ker evalU :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hΦ₀_ker))
      (by rw [finrank_span_singleton hΦ₀_ne, hdim_kerU])
  -- Every `Ψ ∈ H` has `∀ a, Ψ(cons a ·) ∈ ker evalU = span {Φ₀}`, so `Ψ = x_Ψ ⊗ Φ₀`!
  have hH_fac : ∀ Ψ ∈ H, ∃ x : Qudit 3, ∀ s : Fin 4 → Fin 3, Ψ.val s = x (s 0) * Φ₀.val (Fin.tail s) := by
    intro Ψ hΨ
    have hmem_ker : ∀ a : Fin 3,
        (⟨fun t => Ψ.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ.2 a⟩ : GroundSpace1DOpenQ h 3) ∈
          LinearMap.ker evalU := fun a => by
      rw [LinearMap.mem_ker]; ext i
      change uRep i ⬝ᵥ (fun t => Ψ.val (Fin.cons a t)) = 0
      have hm := hcomp (Pi.single a 1) (bU i).val (bU i).2
      rw [Submodule.mem_span_singleton] at hm; rcases hm with ⟨α, hα⟩
      have hdiff : mulLQ (Pi.single a 1) (uRep i) - α • w_rep ∈ QuadIdeal R 4 := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change (QuadIdeal R 4).mkQ (mulLQ (Pi.single a 1) (uRep i) - α • w_rep) = 0
        rw [map_sub, map_smul, hw_rep]
        change algMulL R 3 (Pi.single a 1) ((QuadIdeal R 3).mkQ (uRep i)) - α • w = 0
        rw [huRep i, ← hα, sub_self]
      have hdot0 := dotProduct_eq_zero_of_mem_quadIdeal h hdiff Ψ.2
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul] at hdot0
      have hw0 : w_rep ⬝ᵥ Ψ.val = 0 := hΨ
      rw [hw0, mul_zero, sub_zero] at hdot0
      have hpair : mulLQ (Pi.single a 1) (uRep i) ⬝ᵥ Ψ.val = uRep i ⬝ᵥ (fun t => Ψ.val (Fin.cons a t)) := by
        let e4 : Fin 3 × (Fin 3 → Fin 3) ≃ (Fin 4 → Fin 3) :=
          { toFun := fun p => Fin.cons p.1 p.2, invFun := fun s => (s 0, Fin.tail s),
            left_inv := fun ⟨_, _⟩ => by ext <;> simp, right_inv := fun s => Fin.cons_self_tail s }
        rw [dotProduct, dotProduct, ← Fintype.sum_equiv e4 _ _ (fun _ => rfl), Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun t _ => by simp [e4, mulLQ]
        · intro a' _ ha'; refine Finset.sum_eq_zero fun t _ => by simp [e4, mulLQ, Pi.single_apply, ha']
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
      rw [hpair] at hdot0; exact hdot0
    have hget : ∀ a : Fin 3, ∃ α : ℂ, (⟨fun t => Ψ.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ.2 a⟩ :
        GroundSpace1DOpenQ h 3) = α • Φ₀ := fun a => by
      have hm := hmem_ker a; rw [← hkerU_eq, Submodule.mem_span_singleton] at hm
      rcases hm with ⟨α, hα⟩; exact ⟨α, hα.symm⟩
    choose x hx using hget
    refine ⟨x, fun s => ?_⟩
    have h1 := congr_fun (congr_arg Subtype.val (hx (s 0))) (Fin.tail s)
    simpa [Fin.cons_self_tail] using h1
  -- Pick two linearly independent `Ψ₀, Ψ₁ ∈ H` → two linearly independent `x₀, x₁ ∈ Qudit 3` with `x_i ⊗ Φ₀ ∈ G_4`!
  let H' : Submodule ℂ (QState 3 (Fin 4)) := H.map (GroundSpace1DOpenQ h 4).subtype
  have hdimH' : 2 ≤ Module.finrank ℂ H' := by
    rw [← (Submodule.equivMapOfInjective (GroundSpace1DOpenQ h 4).subtype Subtype.val_injective H).finrank_eq]
    exact hdimH
  let bH : Module.Basis (Fin (Module.finrank ℂ H')) ℂ H :=
    (Module.finBasis ℂ H').map (Submodule.equivMapOfInjective (GroundSpace1DOpenQ h 4).subtype Subtype.val_injective H).symm
  obtain ⟨x₀, hx₀⟩ := hH_fac (bH ⟨0, by omega⟩).val (bH ⟨0, by omega⟩).2
  obtain ⟨x₁, hx₁⟩ := hH_fac (bH ⟨1, by omega⟩).val (bH ⟨1, by omega⟩).2
  have hx_li : LinearIndependent ℂ ![x₀, x₁] := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
    have hdep : g 0 • bH ⟨0, by omega⟩ + g 1 • bH ⟨1, by omega⟩ = 0 := by
      apply Subtype.ext; apply Subtype.ext; ext s
      have ha := congr_fun hg (s 0)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at ha
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, hx₀ s, hx₁ s]
      linear_combination Φ₀.val (Fin.tail s) * ha
    have hdep2 : bH.repr (g 0 • bH ⟨0, by omega⟩ + g 1 • bH ⟨1, by omega⟩) = 0 := by rw [hdep, map_zero]
    intro i; fin_cases i
    · have h0 := congr_arg (fun f => f ⟨0, by omega⟩) hdep2
      simpa [map_add, map_smul, Module.Basis.repr_self, Finsupp.single_apply] using h0
    · have h1 := congr_arg (fun f => f ⟨1, by omega⟩) hdep2
      simpa [map_add, map_smul, Module.Basis.repr_self, Finsupp.single_apply] using h1
  let X2 : Submodule ℂ (Qudit 3) := Submodule.span ℂ (Set.range ![x₀, x₁])
  have hX2_dim : Module.finrank ℂ X2 = 2 := by rw [finrank_span_eq_card hx_li, Fintype.card_fin]
  -- Left 1-site support of `Φ₀`: `L0 := span { a ↦ Φ₀ ![a, b, c] : b, c } ≤ Qudit 3`.
  let L0 : Submodule ℂ (Qudit 3) :=
    Submodule.span ℂ { r : Qudit 3 | ∃ b c : Fin 3, r = fun a => Φ₀.val ![a, b, c] }
  have hX2_L0 : tensorSubspace X2 L0 ≤ opKerQ h := by
    have hgen : ∀ (i : Fin 2) (b c : Fin 3),
        (fun p : Fin 3 × Fin 3 => (![x₀, x₁] i) p.1 * Φ₀.val ![p.2, b, c]) ∈ opKerQ h := fun i b c => by
      have hsat := (applyTwoSiteQ_eq_zero_iff h (by decide : (0 : Fin 4) ≠ ⟨1, by decide⟩)
        (bH ⟨i.val, by omega⟩).val.val).mp ((bH ⟨i.val, by omega⟩).val.2 0 (by decide)) ![b, b, b, c]
      have heq : (fun p : Fin 3 × Fin 3 => (![x₀, x₁] i) p.1 * Φ₀.val ![p.2, b, c]) =
          sliceQ (bH ⟨i.val, by omega⟩).val.val 0 ⟨1, by decide⟩ ![b, b, b, c] := by
        ext ⟨a, d⟩; simp only [sliceQ]
        have hset : setTwoQ ![b, b, b, c] 0 ⟨1, by decide⟩ a d = ![a, d, b, c] := by
          funext k; fin_cases k <;> simp [setTwoQ]
        rw [hset]
        have htail : Fin.tail ![a, d, b, c] = ![d, b, c] := by funext k; fin_cases k <;> rfl
        fin_cases i
        · simpa [htail] using (hx₀ ![a, d, b, c]).symm
        · simpa [htail] using (hx₁ ![a, d, b, c]).symm
      rwa [heq]
    have hten : ∀ x ∈ X2, ∀ r ∈ L0, (fun p : Fin 3 × Fin 3 => x p.1 * r p.2) ∈ opKerQ h := by
      intro x hx r hr
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
        · rintro _ ⟨b, c, rfl⟩; exact hgen i b c
        · have hz : (fun p : Fin 3 × Fin 3 => (![x₀, x₁] i) p.1 * (0 : Qudit 3) p.2) = 0 := by ext ⟨a, d⟩; simp
          rw [hz]; exact (opKerQ h).zero_mem
        · intro u v _ _ hu hv
          have heq : (fun p : Fin 3 × Fin 3 => (![x₀, x₁] i) p.1 * (u + v) p.2) =
              (fun p => (![x₀, x₁] i) p.1 * u p.2) + (fun p => (![x₀, x₁] i) p.1 * v p.2) := by ext ⟨a, d⟩; simp [mul_add]
          rw [heq]; exact (opKerQ h).add_mem hu hv
        · intro α u _ hu
          have heq : (fun p : Fin 3 × Fin 3 => (![x₀, x₁] i) p.1 * (α • u) p.2) =
              α • (fun p => (![x₀, x₁] i) p.1 * u p.2) := by ext ⟨a, d⟩; simp; ring
          rw [heq]; exact (opKerQ h).smul_mem α hu
      · have hz : (fun p : Fin 3 × Fin 3 => (0 : Qudit 3) p.1 * r p.2) = 0 := by ext ⟨a, d⟩; simp
        rw [hz]; exact (opKerQ h).zero_mem
      · intro u v _ _ hu hv
        have heq : (fun p : Fin 3 × Fin 3 => (u + v) p.1 * r p.2) =
            (fun p => u p.1 * r p.2) + (fun p => v p.1 * r p.2) := by ext ⟨a, d⟩; simp [add_mul]
        rw [heq]; exact (opKerQ h).add_mem hu hv
      · intro α u _ hu
        have heq : (fun p : Fin 3 × Fin 3 => (α • u) p.1 * r p.2) =
            α • (fun p => u p.1 * r p.2) := by ext ⟨a, d⟩; simp; ring
        rw [heq]; exact (opKerQ h).smul_mem α hu
    intro N hN; rw [mem_tensorSubspace_iff_slices] at hN
    let bX : Module.Basis (Fin 2) ℂ X2 := Module.Basis.span hx_li
    obtain ⟨X2', hX2'⟩ := Submodule.exists_isCompl X2
    let projX : Qudit 3 →ₗ[ℂ] X2 :=
      LinearMap.fst ℂ X2 X2' ∘ₗ (Submodule.prodEquivOfIsCompl X2 X2' hX2').symm.toLinearMap
    have hproj_id : ∀ x ∈ X2, (projX x : Qudit 3) = x := fun x hx => by
      have h1 : (Submodule.prodEquivOfIsCompl X2 X2' hX2').symm x = (⟨x, hx⟩, 0) :=
        (Submodule.prodEquivOfIsCompl X2 X2' hX2').injective (by rw [LinearEquiv.apply_symm_apply]; simp)
      change ((LinearMap.fst ℂ X2 X2') ((Submodule.prodEquivOfIsCompl X2 X2' hX2').symm x) : Qudit 3) = x
      rw [h1, LinearMap.fst_apply]
    let fX (i : Fin 2) : Qudit 3 := fun a => bX.coord i (projX (Pi.single a 1))
    have hl_mem : ∀ i : Fin 2, (fun b => ∑ a : Fin 3, fX i a * N (a, b)) ∈ L0 := fun i => by
      have heq : (fun b => ∑ a : Fin 3, fX i a * N (a, b)) = ∑ a : Fin 3, fX i a • (fun b => N (a, b)) := by
        ext b; simp [Finset.sum_apply]
      rw [heq]; exact Submodule.sum_mem _ fun a _ => L0.smul_mem _ (hN.2 a)
    have hN_eq : N = (fun p => x₀ p.1 * (∑ a : Fin 3, fX 0 a * N (a, p.2))) +
        (fun p => x₁ p.1 * (∑ a : Fin 3, fX 1 a * N (a, p.2))) := by
      ext ⟨a, b⟩
      let xb : X2 := ⟨fun c => N (c, b), hN.1 b⟩
      have hrep := (bX.sum_repr xb).symm; rw [Fin.sum_univ_two] at hrep
      have hval := congr_fun (congr_arg Subtype.val hrep) a
      have hcoord : ∀ i : Fin 2, bX.repr xb i = ∑ c : Fin 3, fX i c * N (c, b) := fun i => by
        have hexp : (xb : Qudit 3) = ∑ c : Fin 3, N (c, b) • Pi.single c (1 : ℂ) := by
          ext c'; simp [xb, Finset.sum_apply, Pi.single_apply]
        have hlin : bX.coord i (projX (xb : Qudit 3)) = ∑ c : Fin 3, fX i c * N (c, b) := by
          conv_lhs => rw [hexp, map_sum, map_sum]
          refine Finset.sum_congr rfl fun c _ => by simp [fX, mul_comm]
        have hpx : projX (xb : Qudit 3) = xb := Subtype.ext (hproj_id _ xb.2)
        rw [← hlin, hpx, Module.Basis.coord_apply]
      have hb0 : (bX 0 : Qudit 3) = x₀ := by change ((Module.Basis.span hx_li) 0 : Qudit 3) = x₀; rw [Module.Basis.span_apply]; rfl
      have hb1 : (bX 1 : Qudit 3) = x₁ := by change ((Module.Basis.span hx_li) 1 : Qudit 3) = x₁; rw [Module.Basis.span_apply]; rfl
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hb0, hb1, hcoord 0, hcoord 1] at hval ⊢
      linear_combination hval
    rw [hN_eq]
    have hx0_mem : x₀ ∈ X2 := Submodule.subset_span ⟨(0 : Fin 2), rfl⟩
    have hx1_mem : x₁ ∈ X2 := Submodule.subset_span ⟨(1 : Fin 2), rfl⟩
    have hm0 := hten x₀ hx0_mem (fun b => ∑ a : Fin 3, fX 0 a * N (a, b)) (hl_mem 0)
    have hm1 := hten x₁ hx1_mem (fun b => ∑ a : Fin 3, fX 1 a * N (a, b)) (hl_mem 1)
    exact (opKerQ h).add_mem hm0 hm1
  have hL0_pos : 0 < Module.finrank ℂ L0 := by
    have hex : ∃ s : Fin 3 → Fin 3, Φ₀.val s ≠ 0 := by
      by_contra hall; push Not at hall; exact hΦ₀_ne (Subtype.ext (funext hall))
    rcases hex with ⟨s, hs⟩
    rw [Module.finrank_pos_iff]
    refine ⟨⟨⟨fun a => Φ₀.val ![a, s 1, s 2], Submodule.subset_span ⟨s 1, s 2, rfl⟩⟩, 0, fun e => hs ?_⟩⟩
    have h1 := congr_fun (congr_arg Subtype.val e) (s 0)
    have hs' : ![s 0, s 1, s 2] = s := by funext k; fin_cases k <;> rfl
    simpa [hs'] using h1
  have hL0_le2 : Module.finrank ℂ L0 ≤ 2 := by
    by_contra hgt
    have hL0_3 : Module.finrank ℂ L0 = 3 := by
      have hle : Module.finrank ℂ L0 ≤ 3 := (Submodule.finrank_le _).trans (by simp [Qudit])
      omega
    let bL0 : Module.Basis (Fin 3) ℂ L0 := Module.finBasisOfFinrankEq ℂ L0 hL0_3
    let emb6 : (Fin 2 × Fin 3 → ℂ) →ₗ[ℂ] TwoQudit 3 :=
      { toFun := fun C p => ∑ ij : Fin 2 × Fin 3, C ij * ((![x₀, x₁] ij.1) p.1 * (bL0 ij.2 : Qudit 3) p.2)
        map_add' := fun _ _ => by ext ⟨a, b⟩; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun α _ => by ext ⟨a, b⟩; simp [Finset.mul_sum, mul_assoc] }
    have hemb_inj : Function.Injective emb6 := by
      rw [injective_iff_map_eq_zero]; intro C hC
      have hcol : ∀ j : Fin 3, C (0, j) • x₀ + C (1, j) • x₁ = 0 := fun j => by
        ext a
        have hdep : ∑ j' : Fin 3, (C (0, j') * x₀ a + C (1, j') * x₁ a) • bL0 j' = 0 := by
          apply Subtype.ext; ext b; have h1 := congr_fun hC (a, b)
          simp only [emb6, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type, Fin.sum_univ_two,
            Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 ⊢
          rw [← Finset.sum_add_distrib] at h1
          rw [← h1]; refine Finset.sum_congr rfl fun x _ => by ring
        simpa using Fintype.linearIndependent_iff.mp bL0.linearIndependent _ hdep j
      ext ⟨i, j⟩
      have hz := Fintype.linearIndependent_iff.mp hx_li ![C (0, j), C (1, j)] (by rw [Fin.sum_univ_two]; exact hcol j)
      fin_cases i; exact hz 0; exact hz 1
    have hle_K : LinearMap.range emb6 ≤ opKerQ h := by
      rintro _ ⟨C, rfl⟩; apply hX2_L0; rw [mem_tensorSubspace_iff_slices]; constructor
      · intro b
        have heq : (fun a => emb6 C (a, b)) = ∑ ij : Fin 2 × Fin 3, (C ij * (bL0 ij.2 : Qudit 3) b) • (![x₀, x₁] ij.1) := by
          ext a; simp only [emb6, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun _ _ => by ring
        rw [heq]; exact Submodule.sum_mem _ fun ij _ => X2.smul_mem _ (Submodule.subset_span ⟨ij.1, rfl⟩)
      · intro a
        have heq : (fun b => emb6 C (a, b)) = ∑ ij : Fin 2 × Fin 3, (C ij * (![x₀, x₁] ij.1) a) • (bL0 ij.2 : Qudit 3) := by
          ext b; simp only [emb6, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun _ _ => by ring
        rw [heq]; exact Submodule.sum_mem _ fun ij _ => L0.smul_mem _ (bL0 ij.2).2
    have hdim6 := LinearMap.finrank_range_of_inj hemb_inj
    have hle4 := (Submodule.finrank_mono hle_K).trans hdimK.le
    simp at hdim6; omega
  by_cases hL0_2 : Module.finrank ℂ L0 = 2
  · have hinf_pos : 0 < Module.finrank ℂ ↥(X2 ⊓ L0) := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq X2 L0
      have hle3 : Module.finrank ℂ ↥(X2 ⊔ L0) ≤ 3 := (Submodule.finrank_le _).trans (by simp [Qudit])
      omega
    have hinf_ne : X2 ⊓ L0 ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hinf_pos; omega
    obtain ⟨u, ⟨huX, huL⟩, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
    have huu : tensorVecQ u u ∈ opKerQ h := by
      apply hX2_L0; rw [mem_tensorSubspace_iff_slices]; constructor
      · intro b; convert X2.smul_mem (u b) huX using 1; ext a; simp [tensorVecQ]; ring
      · intro a; convert L0.smul_mem (u a) huL using 1; ext b; rfl
    exact (prodStateQ_ff_all_geometries h ⟨u, hu_ne, huu⟩).1
  · -- `dim L0 = 1`: `Φ₀ = v ⊗ k₀` (`v ≠ 0`, `k₀ ∈ opKerQ h`, `k₀ ≠ 0`) and `X2 ⊗ v ≤ opKerQ h`!
    have hL0_1 : Module.finrank ℂ L0 = 1 := by omega
    have hL0_ne : L0 ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hL0_1; omega
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0_ne
    have hL0_eq : Submodule.span ℂ ({v} : Set (Qudit 3)) = L0 :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem))
        (by rw [finrank_span_singleton hv_ne, hL0_1])
    have hΦ0_col : ∀ b c : Fin 3, ∃ α : ℂ, (fun a => Φ₀.val ![a, b, c]) = α • v := fun b c => by
      have hm : (fun a => Φ₀.val ![a, b, c]) ∈ Submodule.span ℂ ({v} : Set _) :=
        hL0_eq.symm ▸ Submodule.subset_span ⟨b, c, rfl⟩
      rw [Submodule.mem_span_singleton] at hm; rcases hm with ⟨α, hα⟩; exact ⟨α, hα.symm⟩
    choose k0 hk0 using fun p : Fin 3 × Fin 3 => hΦ0_col p.1 p.2
    have hΦ0_vk : ∀ a b c : Fin 3, Φ₀.val ![a, b, c] = v a * k0 (b, c) := fun a b c => by
      simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using congr_fun (hk0 (b, c)) a
    have hk0_ne : k0 ≠ 0 := fun h0 => hΦ₀_ne (Subtype.ext (by
      ext s; have hs : ![s 0, s 1, s 2] = s := by funext k; fin_cases k <;> rfl
      rw [← hs, hΦ0_vk, h0]; simp))
    have hex_v : ∃ a₀ : Fin 3, v a₀ ≠ 0 := by by_contra hall; push Not at hall; exact hv_ne (funext hall)
    rcases hex_v with ⟨a₀, ha₀⟩
    have hk0_mem : k0 ∈ opKerQ h := by
      have hsat := (applyTwoSiteQ_eq_zero_iff h (by decide : (1 : Fin 3) ≠ ⟨2, by decide⟩) Φ₀.val).mp
        (Φ₀.2 1 (by decide)) ![a₀, a₀, a₀]
      have hslice : sliceQ Φ₀.val 1 ⟨2, by decide⟩ ![a₀, a₀, a₀] = v a₀ • k0 := by
        ext ⟨b, c⟩; simp only [sliceQ, Pi.smul_apply, smul_eq_mul]
        have hset : setTwoQ ![a₀, a₀, a₀] 1 ⟨2, by decide⟩ b c = ![a₀, b, c] := by
          funext k; fin_cases k <;> simp [setTwoQ]
        rw [hset, hΦ0_vk]
      rw [hslice] at hsat
      have hinv := (opKerQ h).smul_mem (v a₀)⁻¹ hsat
      rwa [smul_smul, inv_mul_cancel₀ ha₀, one_smul] at hinv
    have hXv_le : ∀ x ∈ X2, (fun p : Fin 3 × Fin 3 => x p.1 * v p.2) ∈ opKerQ h := fun x hx => by
      apply hX2_L0; rw [mem_tensorSubspace_iff_slices]; constructor
      · intro b; convert X2.smul_mem (v b) hx using 1; ext a; simp; ring
      · intro a; convert L0.smul_mem (x a) hv_mem using 1
    by_cases hvX : v ∈ X2
    · exact (prodStateQ_ff_all_geometries h ⟨v, hv_ne, hXv_le v hvX⟩).1
    · -- `v ∉ X2`, so `X2 ⊔ span {v} = ⊤`! Look at `Lk0 := span { b ↦ k0 (b, c) : c } ≤ Qudit 3`.
      let Lk0 : Submodule ℂ (Qudit 3) := Submodule.span ℂ (Set.range fun c : Fin 3 => (fun b : Fin 3 => k0 (b, c)))
      have hv_Lk0 : ∀ y ∈ Lk0, (fun p : Fin 3 × Fin 3 => v p.1 * y p.2) ∈ opKerQ h := by
        intro y hy; refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨c, rfl⟩
          have hsat := (applyTwoSiteQ_eq_zero_iff h (by decide : (0 : Fin 3) ≠ ⟨1, by decide⟩) Φ₀.val).mp
            (Φ₀.2 0 (by decide)) ![c, c, c]
          convert hsat using 1; ext ⟨a, b⟩; simp only [sliceQ]
          have hset : setTwoQ ![c, c, c] 0 ⟨1, by decide⟩ a b = ![a, b, c] := by
            funext k; fin_cases k <;> simp [setTwoQ]
          rw [hset, hΦ0_vk]
        · convert (opKerQ h).zero_mem using 1; ext ⟨a, b⟩; simp
        · intro u₁ u₂ _ _ h1 h2
          have heq : (fun p : Fin 3 × Fin 3 => v p.1 * (u₁ + u₂) p.2) =
              (fun p => v p.1 * u₁ p.2) + (fun p => v p.1 * u₂ p.2) := by ext ⟨a, b⟩; simp [mul_add]
          rw [heq]; exact (opKerQ h).add_mem h1 h2
        · intro α u₁ _ h1
          have heq : (fun p : Fin 3 × Fin 3 => v p.1 * (α • u₁) p.2) =
              α • (fun p => v p.1 * u₁ p.2) := by ext ⟨a, b⟩; simp; ring
          rw [heq]; exact (opKerQ h).smul_mem α h1
      -- Functional `φX : Qudit 3 →ₗ ℂ` killing `X2` with `φX v = 1`!
      have hX2_top : X2 ⊔ Submodule.span ℂ ({v} : Set (Qudit 3)) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have hlt : Module.finrank ℂ X2 < Module.finrank ℂ ↥(X2 ⊔ Submodule.span ℂ ({v} : Set (Qudit 3))) :=
          Submodule.finrank_lt_finrank_of_lt
            (lt_of_le_of_ne le_sup_left (fun heq => hvX (heq ▸ Submodule.mem_sup_right (Submodule.subset_span rfl))))
        have hle3 : Module.finrank ℂ ↥(X2 ⊔ Submodule.span ℂ ({v} : Set (Qudit 3))) ≤ 3 :=
          (Submodule.finrank_le _).trans (by simp [Qudit])
        have h3' : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
        rw [h3']; omega
      have hX2_compl : IsCompl X2 (Submodule.span ℂ ({v} : Set (Qudit 3))) := by
        refine ⟨?_, by rw [codisjoint_iff, hX2_top]⟩
        rw [disjoint_iff, eq_bot_iff]; intro x ⟨hxX, hxV⟩
        change x ∈ Submodule.span ℂ ({v} : Set (Qudit 3)) at hxV
        rw [Submodule.mem_span_singleton] at hxV; rcases hxV with ⟨α, rfl⟩
        by_cases hα : α = 0
        · rw [hα, zero_smul]; rfl
        · exfalso; apply hvX
          have h1 := X2.smul_mem α⁻¹ hxX
          rwa [smul_smul, inv_mul_cancel₀ hα, one_smul] at h1
      let bV1 : Module.Basis (Fin 1) ℂ (Submodule.span ℂ ({v} : Set (Qudit 3))) :=
        Module.Basis.mk (v := fun _ : Fin 1 => ⟨v, Submodule.subset_span rfl⟩)
          (by rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
              simp only [Fin.sum_univ_one] at hg
              exact (smul_eq_zero.mp (congr_arg Subtype.val hg)).resolve_right hv_ne)
          (by rintro ⟨x, hx⟩ _
              rw [Submodule.mem_span_singleton] at hx; rcases hx with ⟨α, rfl⟩
              have hmem : (⟨v, Submodule.subset_span rfl⟩ : Submodule.span ℂ ({v} : Set (Qudit 3))) ∈
                  Submodule.span ℂ (Set.range fun _ : Fin 1 =>
                    (⟨v, Submodule.subset_span rfl⟩ : Submodule.span ℂ ({v} : Set (Qudit 3)))) :=
                Submodule.subset_span ⟨(0 : Fin 1), rfl⟩
              exact Submodule.smul_mem _ α hmem)
      let φX : Qudit 3 →ₗ[ℂ] ℂ :=
        bV1.coord 0 ∘ₗ LinearMap.snd ℂ X2 _ ∘ₗ (Submodule.prodEquivOfIsCompl X2 _ hX2_compl).symm.toLinearMap
      have hφX_X : ∀ x ∈ X2, φX x = 0 := fun x hx => by
        have h1 : (Submodule.prodEquivOfIsCompl X2 _ hX2_compl).symm x = (⟨x, hx⟩, 0) :=
          (Submodule.prodEquivOfIsCompl X2 _ hX2_compl).injective (by rw [LinearEquiv.apply_symm_apply]; simp)
        change bV1.coord 0 ((LinearMap.snd ℂ X2 _) ((Submodule.prodEquivOfIsCompl X2 _ hX2_compl).symm x)) = 0
        rw [h1, LinearMap.snd_apply, map_zero]
      have hφX_v : φX v = 1 := by
        have h1 : (Submodule.prodEquivOfIsCompl X2 _ hX2_compl).symm v = (0, bV1 0) :=
          (Submodule.prodEquivOfIsCompl X2 _ hX2_compl).injective (by
            rw [LinearEquiv.apply_symm_apply]; simp [bV1])
        change bV1.coord 0 ((LinearMap.snd ℂ X2 _) ((Submodule.prodEquivOfIsCompl X2 _ hX2_compl).symm v)) = 1
        rw [h1, LinearMap.snd_apply]; simp
      have hdecomp_X : ∀ z : Qudit 3, z - φX z • v ∈ X2 := fun z => by
        set pr := (Submodule.prodEquivOfIsCompl X2 _ hX2_compl).symm z
        have hsum : (pr.1 : Qudit 3) + (pr.2 : Qudit 3) = z := by
          have := (Submodule.prodEquivOfIsCompl X2 _ hX2_compl).apply_symm_apply z; simpa [pr] using this
        have hp2 : (pr.2 : Qudit 3) = φX z • v := by
          have hr := (bV1.sum_repr pr.2).symm; rw [Fin.sum_univ_one] at hr
          have hval := congr_arg Subtype.val hr
          simpa [φX, pr, bV1] using hval
        have heq : z - φX z • v = pr.1.val := by rw [← hp2, ← hsum, add_sub_cancel_right]
        rw [heq]; exact pr.1.2
      have hLk0_pos : 0 < Module.finrank ℂ Lk0 := by
        have hex : ∃ b c : Fin 3, k0 (b, c) ≠ 0 := by
          by_contra hall; push Not at hall; exact hk0_ne (by ext ⟨b, c⟩; exact hall b c)
        rcases hex with ⟨b, c, hbc⟩; rw [Module.finrank_pos_iff]
        exact ⟨⟨⟨fun d => k0 (d, c), Submodule.subset_span ⟨c, rfl⟩⟩, 0, fun e => hbc (congr_fun (congr_arg Subtype.val e) b)⟩⟩
      -- `(X2 ⊗ v) ⊓ (v ⊗ Lk0) = ⊥` → `dim Lk0 ≤ 2`!
      have hLk0_le2 : Module.finrank ℂ Lk0 ≤ 2 := by
        by_contra hgt
        have hLk0_3 : Module.finrank ℂ Lk0 = 3 := by
          have hle : Module.finrank ℂ Lk0 ≤ 3 := (Submodule.finrank_le _).trans (by simp [Qudit])
          omega
        let bLk : Module.Basis (Fin 3) ℂ Lk0 := Module.finBasisOfFinrankEq ℂ Lk0 hLk0_3
        let T5 : Fin 5 → TwoQudit 3 :=
          ![fun p => x₀ p.1 * v p.2, fun p => x₁ p.1 * v p.2,
            fun p => v p.1 * (bLk 0 : Qudit 3) p.2, fun p => v p.1 * (bLk 1 : Qudit 3) p.2,
            fun p => v p.1 * (bLk 2 : Qudit 3) p.2]
        have hT5_li : LinearIndependent ℂ T5 := by
          rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_five] at hg
          have hlk0 : g 2 • bLk 0 + g 3 • bLk 1 + g 4 • bLk 2 = 0 := by
            apply Subtype.ext; ext b
            have h0 : φX (fun a => (g 0 • T5 0 + g 1 • T5 1 + g 2 • T5 2 + g 3 • T5 3 + g 4 • T5 4) (a, b)) = 0 := by
              have hz : (fun a => (g 0 • T5 0 + g 1 • T5 1 + g 2 • T5 2 + g 3 • T5 3 + g 4 • T5 4) (a, b)) = 0 := by
                ext a; exact congr_fun hg (a, b)
              rw [hz, map_zero]
            have hexp : (fun a => (g 0 • T5 0 + g 1 • T5 1 + g 2 • T5 2 + g 3 • T5 3 + g 4 • T5 4) (a, b)) =
                (g 0 * v b) • x₀ + (g 1 * v b) • x₁ +
                (g 2 * (bLk 0 : Qudit 3) b + g 3 * (bLk 1 : Qudit 3) b + g 4 * (bLk 2 : Qudit 3) b) • v := by
              ext a; simp [T5]; ring
            rw [hexp, map_add, map_add, map_smul, map_smul, map_smul,
              hφX_X x₀ (Submodule.subset_span ⟨0, rfl⟩), hφX_X x₁ (Submodule.subset_span ⟨1, rfl⟩), hφX_v] at h0
            simpa using h0
          have hg234 := Fintype.linearIndependent_iff.mp bLk.linearIndependent ![g 2, g 3, g 4]
            (by rw [Fin.sum_univ_three]; exact hlk0)
          have hg2 : g 2 = 0 := hg234 0
          have hg3 : g 3 = 0 := hg234 1
          have hg4 : g 4 = 0 := hg234 2
          rw [hg2, hg3, hg4, zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero] at hg
          have hx01 : g 0 • x₀ + g 1 • x₁ = 0 := by
            ext a; have h1 := congr_fun hg (a, a₀)
            simp only [T5, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one] at h1 ⊢
            exact mul_right_cancel₀ ha₀ (by linear_combination h1)
          have hg01 := Fintype.linearIndependent_iff.mp hx_li ![g 0, g 1] (by rw [Fin.sum_univ_two]; exact hx01)
          intro i; fin_cases i
          · exact hg01 0
          · exact hg01 1
          · exact hg234 0
          · exact hg234 1
          · exact hg234 2
        have hle_K : Submodule.span ℂ (Set.range T5) ≤ opKerQ h := by
          rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
          · exact hXv_le x₀ (Submodule.subset_span ⟨0, rfl⟩)
          · exact hXv_le x₁ (Submodule.subset_span ⟨1, rfl⟩)
          · exact hv_Lk0 _ (bLk 0).2
          · exact hv_Lk0 _ (bLk 1).2
          · exact hv_Lk0 _ (bLk 2).2
        have hdim5 := (Submodule.finrank_mono hle_K).trans hdimK.le
        rw [finrank_span_eq_card hT5_li, Fintype.card_fin] at hdim5; omega
      by_cases hLk0_2 : Module.finrank ℂ Lk0 = 2
      · have hinf_pos : 0 < Module.finrank ℂ ↥(X2 ⊓ Lk0) := by
          have hsum := Submodule.finrank_sup_add_finrank_inf_eq X2 Lk0
          have hle3 : Module.finrank ℂ ↥(X2 ⊔ Lk0) ≤ 3 := (Submodule.finrank_le _).trans (by simp [Qudit])
          omega
        have hinf_ne : X2 ⊓ Lk0 ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hinf_pos; omega
        obtain ⟨u, ⟨huX, huL⟩, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
        exact period2_prodState_imp_ff hu_ne hv_ne (hXv_le u huX) (hv_Lk0 u huL)
      · -- `dim Lk0 = 1`: `k0 = u ⊗ w0` (`u, w0 ≠ 0`), `X2 ⊗ v ≤ K`, `v ⊗ u ∈ K`, `u ⊗ w0 ∈ K`!
        have hLk0_1 : Module.finrank ℂ Lk0 = 1 := by omega
        have hLk0_ne : Lk0 ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hLk0_1; omega
        obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLk0_ne
        have hLk0_eq : Submodule.span ℂ ({u} : Set (Qudit 3)) = Lk0 :=
          Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem))
            (by rw [finrank_span_singleton hu_ne, hLk0_1])
        have hk0_col : ∀ c : Fin 3, ∃ α : ℂ, (fun b => k0 (b, c)) = α • u := fun c => by
          have hm : (fun b => k0 (b, c)) ∈ Submodule.span ℂ ({u} : Set _) :=
            hLk0_eq.symm ▸ Submodule.subset_span ⟨c, rfl⟩
          rw [Submodule.mem_span_singleton] at hm; rcases hm with ⟨α, hα⟩; exact ⟨α, hα.symm⟩
        choose w0 hw0 using hk0_col
        have hk0_uw : ∀ b c : Fin 3, k0 (b, c) = u b * w0 c := fun b c => by
          simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using congr_fun (hw0 c) b
        have hw0_ne : w0 ≠ 0 := fun h0 => hk0_ne (by ext ⟨b, c⟩; rw [hk0_uw, h0]; simp)
        have hvu_mem : (fun p : Fin 3 × Fin 3 => v p.1 * u p.2) ∈ opKerQ h := hv_Lk0 u hu_mem
        have huw_mem : (fun p : Fin 3 × Fin 3 => u p.1 * w0 p.2) ∈ opKerQ h := by
          convert hk0_mem using 1; ext ⟨b, c⟩; exact (hk0_uw b c).symm
        by_cases huX : u ∈ X2
        · exact period2_prodState_imp_ff hu_ne hv_ne (hXv_le u huX) hvu_mem
        · let α₀ : ℂ := φX u
          let x_u : Qudit 3 := u - α₀ • v
          have hx_u_mem : x_u ∈ X2 := hdecomp_X u
          have hα₀_ne : α₀ ≠ 0 := fun h0 => huX (by simpa [x_u, h0] using hx_u_mem)
          by_cases hxu_zero : x_u = 0
          · -- `u = α₀ • v` → `v ⊗ v ∈ opKerQ h`!
            have huv_eq : u = α₀ • v := sub_eq_zero.mp hxu_zero
            have hvv : tensorVecQ v v ∈ opKerQ h := by
              have h1 := (opKerQ h).smul_mem α₀⁻¹ hvu_mem
              convert h1 using 1; ext ⟨a, b⟩; simp [tensorVecQ, huv_eq]; field_simp [hα₀_ne]
            exact (prodStateQ_ff_all_geometries h ⟨v, hv_ne, hvv⟩).1
          · let γ : ℂ := φX w0
            let x_w : Qudit 3 := w0 - γ • v
            have hx_w_mem : x_w ∈ X2 := hdecomp_X w0
            by_cases hxw_zero : x_w = 0
            · -- `w0 = γ • v` (`γ ≠ 0`) → `u ⊗ v ∈ K`, and `x_u ⊗ v ∈ K`, so `v ⊗ v ∈ K`!
              have hγ_ne : γ ≠ 0 := fun h0 => hw0_ne (by simpa [x_w, h0] using hxw_zero)
              have hw_eq : w0 = γ • v := sub_eq_zero.mp hxw_zero
              have huv_K : (fun p : Fin 3 × Fin 3 => u p.1 * v p.2) ∈ opKerQ h := by
                have h1 := (opKerQ h).smul_mem γ⁻¹ huw_mem
                convert h1 using 1; ext ⟨a, b⟩; simp [hw_eq]; field_simp [hγ_ne]
              have hvv : tensorVecQ v v ∈ opKerQ h := by
                have hdiff := (opKerQ h).sub_mem huv_K (hXv_le x_u hx_u_mem)
                have h1 := (opKerQ h).smul_mem α₀⁻¹ hdiff
                convert h1 using 1; ext ⟨a, b⟩; simp [tensorVecQ, x_u]; field_simp [hα₀_ne]; ring
              exact (prodStateQ_ff_all_geometries h ⟨v, hv_ne, hvv⟩).1
            · -- Both `x_u ≠ 0` and `x_w ≠ 0`: construct 4 linearly independent states in `G_3(h)`, contradicting `dim G_3 = 3`!
              exfalso
              have hu_eq : u = α₀ • v + x_u := by simp [x_u]
              have hw_eq : w0 = γ • v + x_w := by simp [x_w]
              let Θ0 : QState 3 (Fin 3) := fun s => x₀ (s 0) * v (s 1) * u (s 2)
              let Θ1 : QState 3 (Fin 3) := fun s => x₁ (s 0) * v (s 1) * u (s 2)
              let Θ2 : QState 3 (Fin 3) := fun s => v (s 0) * u (s 1) * w0 (s 2)
              let Θ3 : QState 3 (Fin 3) := fun s =>
                (u (s 0) * w0 (s 1) - γ * (v (s 0) * u (s 1)) - γ * (x_u (s 0) * v (s 1))) * v (s 2)
              have hΘ0_mem : Θ0 ∈ GroundSpace1DOpenQ h 3 := fun i hi => by
                have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
                rw [applyTwoSiteQ_eq_zero_iff h hne]; intro t; fin_cases i
                · convert (opKerQ h).smul_mem (u (t 2)) (hXv_le x₀ (Submodule.subset_span ⟨0, rfl⟩)) using 1
                  ext ⟨a, b⟩; simp [sliceQ, setTwoQ, Θ0]; ring
                · convert (opKerQ h).smul_mem (x₀ (t 0)) hvu_mem using 1
                  ext ⟨a, b⟩; simp [sliceQ, setTwoQ, Θ0]; ring
                · simp at hi
              have hΘ1_mem : Θ1 ∈ GroundSpace1DOpenQ h 3 := fun i hi => by
                have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
                rw [applyTwoSiteQ_eq_zero_iff h hne]; intro t; fin_cases i
                · convert (opKerQ h).smul_mem (u (t 2)) (hXv_le x₁ (Submodule.subset_span ⟨1, rfl⟩)) using 1
                  ext ⟨a, b⟩; simp [sliceQ, setTwoQ, Θ1]; ring
                · convert (opKerQ h).smul_mem (x₁ (t 0)) hvu_mem using 1
                  ext ⟨a, b⟩; simp [sliceQ, setTwoQ, Θ1]; ring
                · simp at hi
              have hΘ2_mem : Θ2 ∈ GroundSpace1DOpenQ h 3 := fun i hi => by
                have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
                rw [applyTwoSiteQ_eq_zero_iff h hne]; intro t; fin_cases i
                · convert (opKerQ h).smul_mem (w0 (t 2)) hvu_mem using 1
                  ext ⟨a, b⟩; simp [sliceQ, setTwoQ, Θ2]; ring
                · convert (opKerQ h).smul_mem (v (t 0)) huw_mem using 1
                  ext ⟨a, b⟩; simp [sliceQ, setTwoQ, Θ2]; ring
                · simp at hi
              have hΘ3_mem : Θ3 ∈ GroundSpace1DOpenQ h 3 := fun i hi => by
                have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
                rw [applyTwoSiteQ_eq_zero_iff h hne]; intro t; fin_cases i
                · have hcomb : (fun p : Fin 3 × Fin 3 => u p.1 * w0 p.2 - γ * (v p.1 * u p.2) - γ * (x_u p.1 * v p.2)) ∈ opKerQ h := by
                    have h1 := (opKerQ h).sub_mem ((opKerQ h).sub_mem huw_mem ((opKerQ h).smul_mem γ hvu_mem))
                      ((opKerQ h).smul_mem γ (hXv_le x_u hx_u_mem))
                    convert h1 using 1
                  convert (opKerQ h).smul_mem (v (t 2)) hcomb using 1
                  ext ⟨a, b⟩; simp [sliceQ, setTwoQ, Θ3]; ring
                · -- For bond `(1, 2)` at site `0 = t 0`: `Θ3(t 0, b, c) = (v(t 0) • (α₀ • x_w - γ • x_u) + x_u(t 0) • x_w)(b) * v(c) ∈ X2 ⊗ v ≤ opKerQ h`!
                  let y_t0 : Qudit 3 := (v (t 0) * α₀ + x_u (t 0)) • x_w - (v (t 0) * γ) • x_u
                  have hy_mem : y_t0 ∈ X2 :=
                    X2.sub_mem (X2.smul_mem _ hx_w_mem) (X2.smul_mem _ hx_u_mem)
                  convert hXv_le y_t0 hy_mem using 1
                  ext ⟨b, c⟩; simp only [sliceQ, Θ3, y_t0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
                  have hu0 : u (t 0) = α₀ * v (t 0) + x_u (t 0) := by simpa using congr_fun hu_eq (t 0)
                  have hub : u b = α₀ * v b + x_u b := by simpa using congr_fun hu_eq b
                  have hwb : w0 b = γ * v b + x_w b := by simpa using congr_fun hw_eq b
                  have hs0 : ∀ (p1 : 1 < 3) (p2 : 1 + 1 < 3), setTwoQ t ⟨1, p1⟩ ⟨1 + 1, p2⟩ b c 0 = t 0 := fun _ _ => by simp [setTwoQ]
                  have hs1 : ∀ (p1 : 1 < 3) (p2 : 1 + 1 < 3), setTwoQ t ⟨1, p1⟩ ⟨1 + 1, p2⟩ b c 1 = b := fun _ _ => by simp [setTwoQ]
                  have hs2 : ∀ (p1 : 1 < 3) (p2 : 1 + 1 < 3), setTwoQ t ⟨1, p1⟩ ⟨1 + 1, p2⟩ b c 2 = c := fun _ _ => by simp [setTwoQ]
                  rw [hs0, hs1, hs2, hu0, hub, hwb]; ring
                · simp at hi
              let Θvec : Fin 4 → GroundSpace1DOpenQ h 3 :=
                ![⟨Θ0, hΘ0_mem⟩, ⟨Θ1, hΘ1_mem⟩, ⟨Θ2, hΘ2_mem⟩, ⟨Θ3, hΘ3_mem⟩]
              have hΘ_li : LinearIndependent ℂ Θvec := by
                rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_four] at hg
                have hval : ∀ a b c : Fin 3,
                    g 0 * Θ0 ![a, b, c] + g 1 * Θ1 ![a, b, c] + g 2 * Θ2 ![a, b, c] + g 3 * Θ3 ![a, b, c] = 0 := fun a b c => by
                  simpa [Θvec] using congr_fun (congr_arg Subtype.val hg) ![a, b, c]
                -- Apply `φX` to site 0, then `φX` to site 1 → kills `Θ0, Θ1, Θ3`, leaves `g 2 * α₀ * w0 c = 0`!
                have hg2 : g 2 = 0 := by
                  have hex_w : ∃ c₀ : Fin 3, w0 c₀ ≠ 0 := by
                    by_contra hall; push Not at hall; exact hw0_ne (funext hall)
                  rcases hex_w with ⟨c₀, hc₀⟩
                  have hstep1 : ∀ b : Fin 3, g 2 * u b * w0 c₀ + g 3 * (α₀ * x_w b - γ * x_u b) * v c₀ = 0 := fun b => by
                    have h0 : φX (fun a => g 0 * Θ0 ![a, b, c₀] + g 1 * Θ1 ![a, b, c₀] +
                        g 2 * Θ2 ![a, b, c₀] + g 3 * Θ3 ![a, b, c₀]) = 0 := by
                      have hz : (fun a => g 0 * Θ0 ![a, b, c₀] + g 1 * Θ1 ![a, b, c₀] +
                          g 2 * Θ2 ![a, b, c₀] + g 3 * Θ3 ![a, b, c₀]) = 0 := by ext a; exact hval a b c₀
                      rw [hz, map_zero]
                    have hexp : (fun a => g 0 * Θ0 ![a, b, c₀] + g 1 * Θ1 ![a, b, c₀] +
                        g 2 * Θ2 ![a, b, c₀] + g 3 * Θ3 ![a, b, c₀]) =
                        (g 0 * v b * u c₀) • x₀ + (g 1 * v b * u c₀) • x₁ +
                        (g 2 * u b * w0 c₀ + g 3 * (α₀ * x_w b - γ * x_u b) * v c₀) • v +
                        (g 3 * x_w b * v c₀) • x_u := by
                      ext a
                      have hua : u a = α₀ * v a + x_u a := by simpa using congr_fun hu_eq a
                      have hub : u b = α₀ * v b + x_u b := by simpa using congr_fun hu_eq b
                      have hwb : w0 b = γ * v b + x_w b := by simpa using congr_fun hw_eq b
                      simp only [Θ0, Θ1, Θ2, Θ3, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
                        Matrix.tail_cons, hua, hub, hwb]; ring
                    rw [hexp, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
                      hφX_X x₀ (Submodule.subset_span ⟨0, rfl⟩), hφX_X x₁ (Submodule.subset_span ⟨1, rfl⟩),
                      hφX_X x_u hx_u_mem, hφX_v] at h0
                    simpa using h0
                  have hstep2 : φX (fun b => g 2 * u b * w0 c₀ + g 3 * (α₀ * x_w b - γ * x_u b) * v c₀) = 0 := by
                    have hz : (fun b => g 2 * u b * w0 c₀ + g 3 * (α₀ * x_w b - γ * x_u b) * v c₀) = 0 := by
                      ext b; exact hstep1 b
                    rw [hz, map_zero]
                  have hexp2 : (fun b => g 2 * u b * w0 c₀ + g 3 * (α₀ * x_w b - γ * x_u b) * v c₀) =
                      (g 2 * w0 c₀) • u + (g 3 * α₀ * v c₀) • x_w - (g 3 * γ * v c₀) • x_u := by
                    ext b; simp; ring
                  rw [hexp2, map_sub, map_add, map_smul, map_smul, map_smul,
                    hφX_X x_w hx_w_mem, hφX_X x_u hx_u_mem] at hstep2
                  have hmul : g 2 * w0 c₀ * α₀ = 0 := by simpa [α₀] using hstep2
                  exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hα₀_ne)).resolve_right hc₀
                -- Now `g 0 Θ0 + g 1 Θ1 + g 3 Θ3 = 0`. Apply a functional killing `u` (nonzero on `v`) to site 2!
                have hg3 : g 3 = 0 := by
                  -- Note `u = α₀ • v + x_u` with `x_u ≠ 0` and `x_u ∈ X2`, so `u, v` are linearly independent!
                  -- Build functional `ψu` killing `u` with `ψu v = 1` using `X2 = span {x₀, x₁}` and `v ∉ X2`!
                  -- Even simpler: pick a linear functional `ψ_xu : X2 →ₗ ℂ` with `ψ_xu x_u = 1`!
                  -- Then `ψ(z) := φX(z) - α₀ * ψ_xu(z - φX(z) • v)` kills `u = α₀ • v + x_u` and gives `ψ(v) = 1`!
                  let bX : Module.Basis (Fin 2) ℂ X2 := Module.Basis.span hx_li
                  have hex_j : ∃ j : Fin 2, bX.repr ⟨x_u, hx_u_mem⟩ j ≠ 0 := by
                    by_contra hall; push Not at hall
                    exact hxu_zero (congr_arg Subtype.val (bX.repr.injective (show bX.repr ⟨x_u, hx_u_mem⟩ = bX.repr 0 by
                      rw [map_zero]; exact Finsupp.ext fun j => hall j)))
                  rcases hex_j with ⟨j, hj⟩
                  let projX : Qudit 3 →ₗ[ℂ] X2 :=
                    LinearMap.fst ℂ X2 _ ∘ₗ (Submodule.prodEquivOfIsCompl X2 _ hX2_compl).symm.toLinearMap
                  let ψxu : Qudit 3 →ₗ[ℂ] ℂ := (bX.repr ⟨x_u, hx_u_mem⟩ j)⁻¹ • (bX.coord j ∘ₗ projX)
                  have hψxu_v : ψxu v = 0 := by
                    have h1 : (Submodule.prodEquivOfIsCompl X2 _ hX2_compl).symm v = (0, bV1 0) :=
                      (Submodule.prodEquivOfIsCompl X2 _ hX2_compl).injective (by rw [LinearEquiv.apply_symm_apply]; simp [bV1])
                    change (bX.repr ⟨x_u, hx_u_mem⟩ j)⁻¹ * bX.coord j ((LinearMap.fst ℂ X2 _) ((Submodule.prodEquivOfIsCompl X2 _ hX2_compl).symm v)) = 0
                    rw [h1, LinearMap.fst_apply, map_zero, mul_zero]
                  have hψxu_xu : ψxu x_u = 1 := by
                    have h1 : (Submodule.prodEquivOfIsCompl X2 _ hX2_compl).symm x_u = (⟨x_u, hx_u_mem⟩, 0) :=
                      (Submodule.prodEquivOfIsCompl X2 _ hX2_compl).injective (by rw [LinearEquiv.apply_symm_apply]; simp)
                    change (bX.repr ⟨x_u, hx_u_mem⟩ j)⁻¹ * bX.coord j ((LinearMap.fst ℂ X2 _) ((Submodule.prodEquivOfIsCompl X2 _ hX2_compl).symm x_u)) = 1
                    rw [h1, LinearMap.fst_apply, Module.Basis.coord_apply, inv_mul_cancel₀ hj]
                  let ψu : Qudit 3 →ₗ[ℂ] ℂ := φX - α₀ • ψxu
                  have hψu_v : ψu v = 1 := by simp [ψu, hφX_v, hψxu_v]
                  have hψu_u : ψu u = 0 := by
                    rw [hu_eq, map_add, map_smul]; simp [ψu, hφX_v, hψxu_v, hφX_X x_u hx_u_mem, hψxu_xu]
                  -- Apply `ψu` to site 2 of `hval`: gives `g 3 * (u a * w0 b - γ * v a * u b - γ * x_u a * v b) = 0`!
                  have hstep : ∀ a b : Fin 3, g 3 * (u a * w0 b - γ * (v a * u b) - γ * (x_u a * v b)) = 0 := fun a b => by
                    have h0 : ψu (fun c => g 0 * Θ0 ![a, b, c] + g 1 * Θ1 ![a, b, c] +
                        g 2 * Θ2 ![a, b, c] + g 3 * Θ3 ![a, b, c]) = 0 := by
                      have hz : (fun c => g 0 * Θ0 ![a, b, c] + g 1 * Θ1 ![a, b, c] +
                          g 2 * Θ2 ![a, b, c] + g 3 * Θ3 ![a, b, c]) = 0 := by ext c; exact hval a b c
                      rw [hz, map_zero]
                    have hexp : (fun c => g 0 * Θ0 ![a, b, c] + g 1 * Θ1 ![a, b, c] +
                        g 2 * Θ2 ![a, b, c] + g 3 * Θ3 ![a, b, c]) =
                        (g 0 * x₀ a * v b + g 1 * x₁ a * v b) • u +
                        (g 3 * (u a * w0 b - γ * (v a * u b) - γ * (x_u a * v b))) • v := by
                      ext c; simp [Θ0, Θ1, Θ2, Θ3, hg2]; ring
                    rw [hexp, map_add, map_smul, map_smul, hψu_u, hψu_v] at h0
                    simpa using h0
                  -- Apply `ψxu` to site 0 of `hstep`: kills `v`, maps `u, x_u ↦ 1`, leaving `g 3 * x_w b = 0`!
                  have hex_xw : ∃ b₀ : Fin 3, x_w b₀ ≠ 0 := by
                    by_contra hall; push Not at hall; exact hxw_zero (funext hall)
                  rcases hex_xw with ⟨b₀, hb₀⟩
                  have h0 : ψxu (fun a => g 3 * (u a * w0 b₀ - γ * (v a * u b₀) - γ * (x_u a * v b₀))) = 0 := by
                    have hz : (fun a => g 3 * (u a * w0 b₀ - γ * (v a * u b₀) - γ * (x_u a * v b₀))) = 0 := by
                      ext a; exact hstep a b₀
                    rw [hz, map_zero]
                  have hexp : (fun a => g 3 * (u a * w0 b₀ - γ * (v a * u b₀) - γ * (x_u a * v b₀))) =
                      (g 3 * w0 b₀) • u - (g 3 * γ * u b₀) • v - (g 3 * γ * v b₀) • x_u := by
                    ext a; simp; ring
                  have hψxu_u : ψxu u = 1 := by rw [hu_eq, map_add, map_smul, hψxu_v, hψxu_xu]; simp
                  rw [hexp, map_sub, map_sub, map_smul, map_smul, map_smul, hψxu_u, hψxu_v, hψxu_xu] at h0
                  have hmul : g 3 * x_w b₀ = 0 := by
                    have hwb : w0 b₀ = γ * v b₀ + x_w b₀ := by simpa using congr_fun hw_eq b₀
                    simp only [smul_eq_mul, mul_one, mul_zero, sub_zero, hwb] at h0
                    linear_combination h0
                  exact (mul_eq_zero.mp hmul).resolve_right hb₀
                -- Now `g 0 Θ0 + g 1 Θ1 = 0` → `g 0 = g 1 = 0`!
                have hex_u : ∃ c₀ : Fin 3, u c₀ ≠ 0 := by
                  by_contra hall; push Not at hall; exact hu_ne (funext hall)
                rcases hex_u with ⟨c₀, hc₀⟩
                have hx01 : g 0 • x₀ + g 1 • x₁ = 0 := by
                  ext a; have h1 := hval a a₀ c₀
                  simp only [Θ0, Θ1, Θ2, Θ3, hg2, hg3, zero_mul, add_zero, Matrix.cons_val_zero,
                    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1
                  have hfac : (g 0 * x₀ a + g 1 * x₁ a) * (v a₀ * u c₀) = 0 := by linear_combination h1
                  simpa using (mul_eq_zero.mp hfac).resolve_right (mul_ne_zero ha₀ hc₀)
                have hg01 := Fintype.linearIndependent_iff.mp hx_li ![g 0, g 1] (by rw [Fin.sum_univ_two]; exact hx01)
                intro i; fin_cases i
                · exact hg01 0
                · exact hg01 1
                · exact hg2
                · exact hg3
              have hcard := hΘ_li.fintype_card_le_finrank
              rw [hdim3, Fintype.card_fin] at hcard; omega

/-- Local cross product and skew-symmetric matrix in `ℂ³`. -/
private def cross3_c (a b : Qudit 3) : Qudit 3 :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

def skewMat3_c (x : Qudit 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, -x 2, x 1], ![x 2, 0, -x 0], ![-x 1, x 0, 0]]

private lemma skewMat3_c_mulVec (x y : Qudit 3) : skewMat3_c x *ᵥ y = cross3_c x y := by
  ext i; fin_cases i <;> simp [skewMat3_c, cross3_c, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private lemma skewMat3_c_of_skew (S : Matrix (Fin 3) (Fin 3) ℂ) (hS : Sᵀ = -S) :
    S = skewMat3_c ![S 2 1, S 0 2, S 1 0] := by
  have hdiag : ∀ i : Fin 3, S i i = 0 := fun i => by
    have h := congr_fun (congr_fun hS i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    exact (mul_eq_zero.mp (show (2 : ℂ) * S i i = 0 by linear_combination h)).resolve_left two_ne_zero
  have h01 : S 0 1 = -S 1 0 := by simpa using congr_fun (congr_fun hS 1) 0
  have h12 : S 1 2 = -S 2 1 := by simpa using congr_fun (congr_fun hS 2) 1
  have h20 : S 2 0 = -S 0 2 := by simpa using congr_fun (congr_fun hS 0) 2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [skewMat3_c, hdiag 0, hdiag 1, hdiag 2, h01, h12, h20]

private lemma skewMat3_c_add (x y : Qudit 3) : skewMat3_c (x + y) = skewMat3_c x + skewMat3_c y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [skewMat3_c] <;> ring

private lemma skewMat3_c_smul (α : ℂ) (x : Qudit 3) : skewMat3_c (α • x) = α • skewMat3_c x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [skewMat3_c]

private lemma finrank_so3_mulVec (w : Qudit 3) (hw : w ≠ 0) :
    Module.finrank ℂ (Submodule.span ℂ {u : Qudit 3 | ∃ x : Qudit 3, u = skewMat3_c x *ᵥ w}) = 2 := by
  let f : Qudit 3 →ₗ[ℂ] Qudit 3 :=
    { toFun := fun x => skewMat3_c x *ᵥ w
      map_add' := fun x y => by rw [skewMat3_c_add, Matrix.add_mulVec]
      map_smul' := fun α x => by rw [skewMat3_c_smul, Matrix.smul_mulVec]; rfl }
  have hspan : Submodule.span ℂ {u : Qudit 3 | ∃ x : Qudit 3, u = skewMat3_c x *ᵥ w} = LinearMap.range f := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩
    · rintro _ ⟨x, rfl⟩; exact Submodule.subset_span ⟨x, rfl⟩
  rw [hspan]
  -- `ker f = span {w}`, so `dim ker f = 1`, hence `dim range f = 2`!
  have hker : LinearMap.ker f = Submodule.span ℂ ({w} : Set (Qudit 3)) := by
    apply le_antisymm
    · intro x hx
      have hcross : cross3_c x w = 0 := by simpa [f, skewMat3_c_mulVec] using hx
      have h0 := congr_fun hcross 0; have h1 := congr_fun hcross 1; have h2 := congr_fun hcross 2
      simp only [cross3_c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply] at h0 h1 h2
      rw [Submodule.mem_span_singleton]
      by_cases hw0 : w 0 ≠ 0
      · refine ⟨x 0 / w 0, ?_⟩; ext i; fin_cases i
        · simp; field_simp [hw0]
        · simp; field_simp [hw0]; linear_combination h2
        · simp; field_simp [hw0]; linear_combination -h1
      · push Not at hw0
        by_cases hw1 : w 1 ≠ 0
        · refine ⟨x 1 / w 1, ?_⟩; ext i; fin_cases i
          · simp [hw0]; rw [hw0, mul_zero, sub_zero] at h2; exact (mul_eq_zero.mp h2).resolve_right hw1 |>.symm
          · simp; field_simp [hw1]
          · simp; field_simp [hw1]; linear_combination h0
        · push Not at hw1
          have hw2 : w 2 ≠ 0 := fun h => hw (by ext i; fin_cases i; exact hw0; exact hw1; exact h)
          refine ⟨x 2 / w 2, ?_⟩; ext i; fin_cases i
          · simp [hw0]; rw [hw0, mul_zero, zero_sub, neg_eq_zero] at h1; exact (mul_eq_zero.mp h1).resolve_right hw2 |>.symm
          · simp [hw1]; rw [hw1, mul_zero, sub_zero] at h0; exact (mul_eq_zero.mp h0).resolve_right hw2 |>.symm
          · simp; field_simp [hw2]
    · rw [Submodule.span_le]; intro x hx; rcases Set.mem_singleton_iff.mp hx with rfl
      change f x = 0; simp only [f, LinearMap.coe_mk, AddHom.coe_mk, skewMat3_c_mulVec]
      ext i; fin_cases i <;> simp [cross3_c, mul_comm]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hker, finrank_span_singleton hw] at hrn
  have h3 : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
  omega

/-- **Six-Line Symmetric-Part Rigidity of `so₃(ℂ)`**:
    If `X, M : Matrix (Fin 3) (Fin 3) ℂ` satisfy `∀ k : Fin 3, skewMat3_c (Pi.single k 1) * X ∈ so₃ ⊔ span {M}`,
    then `X = (X 0 0) • 1`! -/
private lemma so3_mul_mem_so3_sup_span_imp_scalar (X M : Matrix (Fin 3) (Fin 3) ℂ)
    (hmem : ∀ k : Fin 3, ∃ (S : Matrix (Fin 3) (Fin 3) ℂ) (c : ℂ),
      Sᵀ = -S ∧ skewMat3_c (Pi.single k 1) * X = S + c • M) :
    X = (X 0 0) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  choose S c hS hEq using hmem
  let m : Matrix (Fin 3) (Fin 3) ℂ := M + Mᵀ
  have hsym : ∀ k : Fin 3,
      skewMat3_c (Pi.single k 1) * X - Xᵀ * skewMat3_c (Pi.single k 1) = c k • m := fun k => by
    have hskew : (skewMat3_c (Pi.single k 1))ᵀ = -skewMat3_c (Pi.single k 1) := by
      ext i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [skewMat3_c]
    have hT := congr_arg Matrix.transpose (hEq k)
    rw [Matrix.transpose_mul, hskew, Matrix.mul_neg, Matrix.transpose_add, hS k, Matrix.transpose_smul] at hT
    have hsum : (skewMat3_c (Pi.single k 1) * X) + -(Xᵀ * skewMat3_c (Pi.single k 1)) =
        (S k + c k • M) + (-S k + c k • Mᵀ) := congr_arg₂ (· + ·) (hEq k) hT
    ext i j
    have hij := congr_fun (congr_fun hsum i) j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, m] at hij ⊢
    linear_combination hij
  -- Extract explicit entries of `hsym 0, hsym 1, hsym 2`!
  have eEntry : ∀ k i j : Fin 3,
      (∑ l : Fin 3, skewMat3_c (Pi.single k 1) i l * X l j) -
        (∑ l : Fin 3, X l i * skewMat3_c (Pi.single k 1) l j) = c k * m i j := fun k i j => by
    have h := congr_fun (congr_fun (hsym k) i) j
    simpa only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] using h
  have h0_00 : c 0 * m 0 0 = 0 := by
    have := eEntry 0 0 0; simp [Fin.sum_univ_three, skewMat3_c] at this; exact mul_eq_zero.mpr this
  have h1_11 : c 1 * m 1 1 = 0 := by
    have := eEntry 1 1 1; simp [Fin.sum_univ_three, skewMat3_c] at this; exact mul_eq_zero.mpr this
  have h2_22 : c 2 * m 2 2 = 0 := by
    have := eEntry 2 2 2; simp [Fin.sum_univ_three, skewMat3_c] at this; exact mul_eq_zero.mpr this
  have h0_11 : -2 * X 2 1 = c 0 * m 1 1 := by
    have := eEntry 0 1 1; simp [Fin.sum_univ_three, skewMat3_c] at this; linear_combination this
  have h0_22 : 2 * X 1 2 = c 0 * m 2 2 := by
    have := eEntry 0 2 2; simp [Fin.sum_univ_three, skewMat3_c] at this; linear_combination this
  have h0_01 : -X 2 0 = c 0 * m 0 1 := by
    have := eEntry 0 0 1; simp [Fin.sum_univ_three, skewMat3_c] at this; linear_combination this
  have h0_02 : X 1 0 = c 0 * m 0 2 := by
    have := eEntry 0 0 2; simp [Fin.sum_univ_three, skewMat3_c] at this; linear_combination this
  have h0_12 : X 1 1 - X 2 2 = c 0 * m 1 2 := by
    have := eEntry 0 1 2; simp [Fin.sum_univ_three, skewMat3_c] at this; linear_combination this
  have h1_00 : 2 * X 2 0 = c 1 * m 0 0 := by
    have := eEntry 1 0 0; simp [Fin.sum_univ_three, skewMat3_c] at this; linear_combination this
  have h1_22 : -2 * X 0 2 = c 1 * m 2 2 := by
    have := eEntry 1 2 2; simp [Fin.sum_univ_three, skewMat3_c] at this; linear_combination this
  have h1_01 : X 2 1 = c 1 * m 0 1 := by
    have := eEntry 1 0 1; simp [Fin.sum_univ_three, skewMat3_c] at this; linear_combination this
  have h1_02 : X 2 2 - X 0 0 = c 1 * m 0 2 := by
    have := eEntry 1 0 2; simp [Fin.sum_univ_three, skewMat3_c] at this; linear_combination this
  have h1_12 : -X 0 1 = c 1 * m 1 2 := by
    have := eEntry 1 1 2; simp [Fin.sum_univ_three, skewMat3_c] at this; linear_combination this
  have h2_00 : -2 * X 1 0 = c 2 * m 0 0 := by
    have := eEntry 2 0 0; simp [Fin.sum_univ_three, skewMat3_c] at this; linear_combination this
  have h2_11 : 2 * X 0 1 = c 2 * m 1 1 := by
    have := eEntry 2 1 1; simp [Fin.sum_univ_three, skewMat3_c] at this; linear_combination this
  have h2_01 : X 0 0 - X 1 1 = c 2 * m 0 1 := by
    have := eEntry 2 0 1; simp [Fin.sum_univ_three, skewMat3_c] at this; linear_combination this
  have h2_02 : -X 1 2 = c 2 * m 0 2 := by
    have := eEntry 2 0 2; simp [Fin.sum_univ_three, skewMat3_c] at this; linear_combination this
  have h2_12 : X 0 2 = c 2 * m 1 2 := by
    have := eEntry 2 1 2; simp [Fin.sum_univ_three, skewMat3_c] at this; linear_combination this
  -- Prove `c k * m i j = 0` for all `k` and `(i, j) ∈ {(0,0),(1,1),(2,2),(0,1),(0,2),(1,2)}`!
  have hcm0 : ∀ k : Fin 3, c k * m 0 0 = 0 ∧ c k * m 1 1 = 0 ∧ c k * m 2 2 = 0 ∧
      c k * m 0 1 = 0 ∧ c k * m 0 2 = 0 ∧ c k * m 1 2 = 0 := by
    have hm_zero_of_c : (c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0) →
        m 0 0 = 0 ∧ m 1 1 = 0 ∧ m 2 2 = 0 ∧ m 0 1 = 0 ∧ m 0 2 = 0 ∧ m 1 2 = 0 := by
      rintro (hc0 | hc1 | hc2)
      · have hm00 : m 0 0 = 0 := (mul_eq_zero.mp h0_00).resolve_left hc0
        have hm01 : m 0 1 = 0 := (mul_eq_zero.mp (show (2 * c 0) * m 0 1 = 0 by linear_combination -2 * h0_01 - h1_00 - c 1 * hm00)).resolve_left (mul_ne_zero two_ne_zero hc0)
        have hm02 : m 0 2 = 0 := (mul_eq_zero.mp (show (2 * c 0) * m 0 2 = 0 by linear_combination -2 * h0_02 - h2_00 - c 2 * hm00)).resolve_left (mul_ne_zero two_ne_zero hc0)
        have hm12 : m 1 2 = 0 := (mul_eq_zero.mp (show c 0 * m 1 2 = 0 by linear_combination -(h0_12 + h1_02 + h2_01) - c 1 * hm02 - c 2 * hm01)).resolve_left hc0
        have hm11 : m 1 1 = 0 := (mul_eq_zero.mp (show c 0 * m 1 1 = 0 by linear_combination -(h0_11 + 2 * h1_01) - 2 * c 1 * hm01)).resolve_left hc0
        have hm22 : m 2 2 = 0 := (mul_eq_zero.mp (show c 0 * m 2 2 = 0 by linear_combination -(h0_22 + 2 * h2_02) - 2 * c 2 * hm02)).resolve_left hc0
        exact ⟨hm00, hm11, hm22, hm01, hm02, hm12⟩
      · have hm11 : m 1 1 = 0 := (mul_eq_zero.mp h1_11).resolve_left hc1
        have hm01 : m 0 1 = 0 := (mul_eq_zero.mp (show (2 * c 1) * m 0 1 = 0 by linear_combination -(h0_11 + 2 * h1_01) - c 0 * hm11)).resolve_left (mul_ne_zero two_ne_zero hc1)
        have hm12 : m 1 2 = 0 := (mul_eq_zero.mp (show (2 * c 1) * m 1 2 = 0 by linear_combination -(h2_11 + 2 * h1_12) - c 2 * hm11)).resolve_left (mul_ne_zero two_ne_zero hc1)
        have hm02 : m 0 2 = 0 := (mul_eq_zero.mp (show c 1 * m 0 2 = 0 by linear_combination -(h0_12 + h1_02 + h2_01) - c 0 * hm12 - c 2 * hm01)).resolve_left hc1
        have hm00 : m 0 0 = 0 := (mul_eq_zero.mp (show c 1 * m 0 0 = 0 by linear_combination -(2 * h0_01 + h1_00) - 2 * c 0 * hm01)).resolve_left hc1
        have hm22 : m 2 2 = 0 := (mul_eq_zero.mp (show c 1 * m 2 2 = 0 by linear_combination -(h1_22 + 2 * h2_12) - 2 * c 2 * hm12)).resolve_left hc1
        exact ⟨hm00, hm11, hm22, hm01, hm02, hm12⟩
      · have hm22 : m 2 2 = 0 := (mul_eq_zero.mp h2_22).resolve_left hc2
        have hm02 : m 0 2 = 0 := (mul_eq_zero.mp (show (2 * c 2) * m 0 2 = 0 by linear_combination -(h0_22 + 2 * h2_02) - c 0 * hm22)).resolve_left (mul_ne_zero two_ne_zero hc2)
        have hm12 : m 1 2 = 0 := (mul_eq_zero.mp (show (2 * c 2) * m 1 2 = 0 by linear_combination -(h1_22 + 2 * h2_12) - c 1 * hm22)).resolve_left (mul_ne_zero two_ne_zero hc2)
        have hm01 : m 0 1 = 0 := (mul_eq_zero.mp (show c 2 * m 0 1 = 0 by linear_combination -(h0_12 + h1_02 + h2_01) - c 0 * hm12 - c 1 * hm02)).resolve_left hc2
        have hm00 : m 0 0 = 0 := (mul_eq_zero.mp (show c 2 * m 0 0 = 0 by linear_combination -(2 * h0_02 + h2_00) - 2 * c 0 * hm02)).resolve_left hc2
        have hm11 : m 1 1 = 0 := (mul_eq_zero.mp (show c 2 * m 1 1 = 0 by linear_combination -(h2_11 + 2 * h1_12) - 2 * c 1 * hm12)).resolve_left hc2
        exact ⟨hm00, hm11, hm22, hm01, hm02, hm12⟩
    intro k
    by_cases hck : c k = 0
    · simp [hck]
    · have hor : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by fin_cases k; exact Or.inl hck; exact Or.inr (Or.inl hck); exact Or.inr (Or.inr hck)
      obtain ⟨h00, h11, h22, h01, h02, h12⟩ := hm_zero_of_c hor
      simp [h00, h11, h22, h01, h02, h12]
  have hx01 : X 0 1 = 0 := by linear_combination -h1_12 - (hcm0 1).2.2.2.2.2
  have hx02 : X 0 2 = 0 := by linear_combination h2_12 + (hcm0 2).2.2.2.2.2
  have hx10 : X 1 0 = 0 := by linear_combination h0_02 + (hcm0 0).2.2.2.2.1
  have hx12 : X 1 2 = 0 := by linear_combination -h2_02 - (hcm0 2).2.2.2.2.1
  have hx20 : X 2 0 = 0 := by linear_combination -h0_01 - (hcm0 0).2.2.2.1
  have hx21 : X 2 1 = 0 := by linear_combination h1_01 + (hcm0 1).2.2.2.1
  have hx11 : X 1 1 = X 0 0 := by linear_combination -h2_01 - (hcm0 2).2.2.2.1
  have hx22 : X 2 2 = X 0 0 := by linear_combination h1_02 + (hcm0 1).2.2.2.2.1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hx01, hx02, hx10, hx12, hx20, hx21, hx11, hx22]

set_option maxHeartbeats 800000 in
/-- **Complete Classification of Subspaces `V ≤ M₃(ℂ)` with `dim V ≥ 3`, No Common Left Kernel,
    and `dim(so₃ · V) ≤ 4`**:
    The ONLY possibility is rank-1 matrices sharing a single common row (`V = ℂ³ ⊗ rᵀ`)! -/
theorem so3_mul_subspace_dim_le_four_classify
    (V : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ))
    (hdimV : 3 ≤ Module.finrank ℂ V)
    (hno_left : ∀ u : Fin 3 → ℂ, (∀ B ∈ V, Bᵀ *ᵥ u = 0) → u = 0)
    (hdim_so3V : Module.finrank ℂ
      (Submodule.span ℂ {M : Matrix (Fin 3) (Fin 3) ℂ | ∃ x : Qudit 3, ∃ B ∈ V, M = skewMat3_c x * B}) ≤ 4) :
    ∃ r : Fin 3 → ℂ, r ≠ 0 ∧ ∀ B ∈ V, ∃ v : Fin 3 → ℂ, ∀ i j : Fin 3, B i j = v i * r j := by
  classical
  let S_prod : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) :=
    Submodule.span ℂ {M : Matrix (Fin 3) (Fin 3) ℂ | ∃ x : Qudit 3, ∃ B ∈ V, M = skewMat3_c x * B}
  -- Step 1: Every `B ∈ V` is SINGULAR (`B.det = 0`)!
  have hsing : ∀ B ∈ V, B.det = 0 := by
    intro B₀ hB₀; by_contra hd0
    have hB₀_unit : IsUnit B₀.det := isUnit_iff_ne_zero.mpr hd0
    -- Multiply `S_prod` on the right by `B₀⁻¹`: contains `so₃` (dim 3) and has dim ≤ 4, so `≤ so₃ ⊔ span {M₀}`!
    let mulR_inv : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
      { toFun := fun A => A * B₀⁻¹
        map_add' := fun _ _ => Matrix.add_mul _ _ _
        map_smul' := fun _ _ => Matrix.smul_mul _ _ _ }
    let S' : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) := S_prod.map mulR_inv
    have hS'_le4 : Module.finrank ℂ S' ≤ 4 := (Submodule.finrank_map_le _ _).trans hdim_so3V
    let SO3 : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) :=
      Submodule.span ℂ {A : Matrix (Fin 3) (Fin 3) ℂ | Aᵀ = -A}
    have hSO3_le : SO3 ≤ S' := by
      dsimp only [SO3]; rw [Submodule.span_le]; rintro A hA
      have hA_eq := skewMat3_c_of_skew A hA
      refine ⟨skewMat3_c ![A 2 1, A 0 2, A 1 0] * B₀,
        Submodule.subset_span ⟨![A 2 1, A 0 2, A 1 0], B₀, hB₀, rfl⟩, ?_⟩
      change (skewMat3_c ![A 2 1, A 0 2, A 1 0] * B₀) * B₀⁻¹ = A
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hB₀_unit, Matrix.mul_one, ← hA_eq]
    have hSO3_dim : Module.finrank ℂ SO3 = 3 := by
      let f : Qudit 3 →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
        { toFun := skewMat3_c, map_add' := skewMat3_c_add, map_smul' := skewMat3_c_smul }
      have hfinj : Function.Injective f := by
        rw [injective_iff_map_eq_zero]; intro x hx; ext i; fin_cases i
        · have := congr_fun (congr_fun hx 2) 1; simpa [f, skewMat3_c] using this
        · have := congr_fun (congr_fun hx 0) 2; simpa [f, skewMat3_c] using this
        · have := congr_fun (congr_fun hx 1) 0; simpa [f, skewMat3_c] using this
      have hrng : LinearMap.range f = SO3 := by
        apply le_antisymm
        · rintro _ ⟨x, rfl⟩; exact Submodule.subset_span
            (by ext i j; fin_cases i <;> fin_cases j <;> simp [f, skewMat3_c])
        · dsimp only [SO3]; rw [Submodule.span_le]; rintro A hA; exact ⟨![A 2 1, A 0 2, A 1 0], (skewMat3_c_of_skew A hA).symm⟩
      rw [← hrng, LinearMap.finrank_range_of_inj hfinj]; simp [Qudit]
    -- Find a single matrix `M₀` such that `S' ≤ SO3 ⊔ span {M₀}`!
    have hex_M₀ : ∃ M₀ : Matrix (Fin 3) (Fin 3) ℂ, S' ≤ SO3 ⊔ Submodule.span ℂ ({M₀} : Set _) := by
      by_cases heq : SO3 = S'
      · exact ⟨0, by rw [← heq]; exact le_sup_left⟩
      · have hex : ∃ M₀ ∈ S', M₀ ∉ SO3 := by
          by_contra hall; push Not at hall
          exact heq (le_antisymm hSO3_le hall)
        rcases hex with ⟨M₀, hM₀_S', hM₀_nSO3⟩
        refine ⟨M₀, ?_⟩
        have hle : SO3 ⊔ Submodule.span ℂ ({M₀} : Set _) ≤ S' :=
          sup_le hSO3_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hM₀_S'))
        have hlt : Module.finrank ℂ SO3 < Module.finrank ℂ ↥(SO3 ⊔ Submodule.span ℂ ({M₀} : Set _)) :=
          Submodule.finrank_lt_finrank_of_lt
            (lt_of_le_of_ne le_sup_left (fun e => hM₀_nSO3 (e ▸ Submodule.mem_sup_right (Submodule.subset_span rfl))))
        exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm.le
    rcases hex_M₀ with ⟨M₀, hS'_le⟩
    -- Every `B ∈ V` satisfies `B * B₀⁻¹ = α • 1`, so `V ≤ span {B₀}`, contradicting `dim V ≥ 3`!
    have hV_le1 : V ≤ Submodule.span ℂ ({B₀} : Set _) := by
      intro B hB
      have hX_mem : ∀ k : Fin 3, ∃ (S : Matrix (Fin 3) (Fin 3) ℂ) (c : ℂ),
          Sᵀ = -S ∧ skewMat3_c (Pi.single k 1) * (B * B₀⁻¹) = S + c • M₀ := fun k => by
        have hm : skewMat3_c (Pi.single k 1) * (B * B₀⁻¹) ∈ SO3 ⊔ Submodule.span ℂ ({M₀} : Set _) := by
          apply hS'_le
          refine ⟨skewMat3_c (Pi.single k 1) * B, Submodule.subset_span ⟨Pi.single k 1, B, hB, rfl⟩, ?_⟩
          change (skewMat3_c (Pi.single k 1) * B) * B₀⁻¹ = _; rw [Matrix.mul_assoc]
        rcases Submodule.mem_sup.mp hm with ⟨S, hS, T, hT, hsum⟩
        rw [Submodule.mem_span_singleton] at hT; rcases hT with ⟨c, rfl⟩
        have hS_skew : Sᵀ = -S := by
          let SkewSub : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) :=
            { carrier := {A | Aᵀ = -A}
              add_mem' := fun {A₁ A₂} h1 h2 => by show (A₁ + A₂)ᵀ = -(A₁ + A₂); rw [Matrix.transpose_add, h1, h2, neg_add]
              zero_mem' := by show (0 : Matrix (Fin 3) (Fin 3) ℂ)ᵀ = -0; simp
              smul_mem' := fun α {A} hA => by show (α • A)ᵀ = -(α • A); rw [Matrix.transpose_smul, hA, smul_neg] }
          exact (Submodule.span_le.mpr (fun _ h => h) : SO3 ≤ SkewSub) hS
        exact ⟨S, c, hS_skew, hsum.symm⟩
      have hX := so3_mul_mem_so3_sup_span_imp_scalar (B * B₀⁻¹) M₀ hX_mem
      rw [Submodule.mem_span_singleton]
      refine ⟨(B * B₀⁻¹) 0 0, ?_⟩
      have hmul := congr_arg (· * B₀) hX
      simpa [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hB₀_unit, Matrix.smul_mul] using hmul.symm
    have hB₀_ne : B₀ ≠ 0 := fun h0 => hd0 (by rw [h0, Matrix.det_zero])
    have hle1 := (Submodule.finrank_mono hV_le1).trans (finrank_span_singleton hB₀_ne).le
    omega
  -- Helper: any 3D subspace `V₃ ≤ V` with a common right kernel `r₁ ≠ 0` must actually have a 2D common right kernel!
  have hcommon_right_ker : ∀ (V₃ : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ)),
      V₃ ≤ V → Module.finrank ℂ V₃ = 3 →
      (∃ r₁ : Fin 3 → ℂ, r₁ ≠ 0 ∧ ∀ B ∈ V₃, B *ᵥ r₁ = 0) →
      ∃ r : Fin 3 → ℂ, r ≠ 0 ∧ ∀ B ∈ V₃, ∃ v : Fin 3 → ℂ, ∀ i j : Fin 3, B i j = v i * r j := by
    intro V₃ hV₃_le hdimV₃ ⟨r₁, hr₁_ne, hr₁_ker⟩
    -- Extend `r₁` to a basis `[c0, c1, r₁]` of `ℂ³` (invertible matrix `Q` with col 2 = `r₁`), so `B * Q` has col 2 = 0!
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (Submodule.span ℂ ({r₁} : Set (Fin 3 → ℂ)))
    have hdimC : Module.finrank ℂ C = 2 := by
      have hsum := Submodule.finrank_add_eq_of_isCompl hC
      rw [finrank_span_singleton hr₁_ne] at hsum
      have h3 : Module.finrank ℂ (Fin 3 → ℂ) = 3 := by simp
      omega
    let bC : Module.Basis (Fin 2) ℂ C := Module.finBasisOfFinrankEq ℂ C hdimC
    let qCol : Fin 3 → (Fin 3 → ℂ) := ![(bC 0).val, (bC 1).val, r₁]
    let Q : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => qCol j i
    have hQ_unit : IsUnit Q.det := by
      rw [isUnit_iff_ne_zero]; intro hd0
      obtain ⟨g, hg_ne, hg0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0
      have hsum : g 0 • (bC 0).val + g 1 • (bC 1).val + g 2 • r₁ = 0 := by
        ext i; have hi := congr_fun hg0 i
        simp only [Q, qCol, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hi ⊢
        linear_combination hi
      have hmemC : g 0 • (bC 0).val + g 1 • (bC 1).val ∈ C := C.add_mem (C.smul_mem _ (bC 0).2) (C.smul_mem _ (bC 1).2)
      have hmemR : g 2 • r₁ ∈ Submodule.span ℂ ({r₁} : Set _) := Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      have hzR : g 2 • r₁ = 0 := by
        have hin : g 2 • r₁ ∈ Submodule.span ℂ ({r₁} : Set _) ⊓ C :=
          ⟨hmemR, (eq_neg_of_add_eq_zero_right hsum) ▸ C.neg_mem hmemC⟩
        rwa [hC.inf_eq_bot, Submodule.mem_bot] at hin
      have hg2 : g 2 = 0 := (smul_eq_zero.mp hzR).resolve_right hr₁_ne
      rw [hg2, zero_smul, add_zero] at hsum
      have hg01 := Fintype.linearIndependent_iff.mp bC.linearIndependent ![g 0, g 1]
        (by rw [Fin.sum_univ_two]; exact Subtype.ext hsum)
      exact hg_ne (by ext i; fin_cases i; exact hg01 0; exact hg01 1; exact hg2)
    -- Map `V₃` to `W3 := V₃ * Q` (every matrix in `W3` has column 2 = 0, and `dim(so₃ * W3) ≤ 4`)!
    let mulQ : Matrix (Fin 3) (Fin 3) ℂ ≃ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
      { toFun := fun A => A * Q, invFun := fun A => A * Q⁻¹,
        left_inv := fun A => by simp [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ_unit],
        right_inv := fun A => by simp [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQ_unit],
        map_add' := fun _ _ => Matrix.add_mul _ _ _, map_smul' := fun _ _ => Matrix.smul_mul _ _ _ }
    let W3 : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) := V₃.map mulQ.toLinearMap
    have hdimW3 : Module.finrank ℂ W3 = 3 := by rw [LinearEquiv.finrank_map_eq, hdimV₃]
    have hW3_col2 : ∀ A ∈ W3, ∀ i : Fin 3, A i 2 = 0 := by
      rintro _ ⟨B, hB, rfl⟩ i
      have h1 := congr_fun (hr₁_ker B hB) i
      simpa [mulQ, Q, qCol, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h1
    let SW : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) :=
      Submodule.span ℂ {M | ∃ x : Qudit 3, ∃ A ∈ W3, M = skewMat3_c x * A}
    have hSW_le4 : Module.finrank ℂ SW ≤ 4 := by
      have hle : SW ≤ S_prod.map mulQ.toLinearMap := by
        dsimp only [SW]; rw [Submodule.span_le]; rintro _ ⟨x, _, ⟨B, hB, rfl⟩, rfl⟩
        exact ⟨skewMat3_c x * B, Submodule.subset_span ⟨x, B, hV₃_le hB, rfl⟩, by simp [mulQ, Matrix.mul_assoc]⟩
      exact (Submodule.finrank_mono hle).trans (by rw [LinearEquiv.finrank_map_eq]; exact hdim_so3V)
    -- Project `W3` onto Column 0 (`π0`) and Column 1 (`π1`)!
    let π0 : W3 →ₗ[ℂ] Qudit 3 :=
      { toFun := fun A i => A.val i 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let π1 : W3 →ₗ[ℂ] Qudit 3 :=
      { toFun := fun A i => A.val i 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    -- Prove `∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ ∀ A ∈ W3, ∀ i, α * A i 0 + β * A i 1 = 0`!
    have hcol_dep : ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ ∀ A ∈ W3, ∀ i : Fin 3, α * A i 0 + β * A i 1 = 0 := by
      by_cases hker0 : LinearMap.ker π0 = ⊥
      · -- `π0 : W3 ≃ₗ Qudit 3` is an isomorphism! So `W3 = {[x, T x, 0] : x ∈ ℂ³}` for `T : Qudit 3 →ₗ Qudit 3`!
        have hbij0 : Function.Bijective π0 := by
          have hinj : Function.Injective π0 := LinearMap.ker_eq_bot.mp hker0
          refine ⟨hinj, ?_⟩
          have hrn := LinearMap.finrank_range_add_finrank_ker π0
          rw [hker0, finrank_bot, add_zero, hdimW3] at hrn
          exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by rw [hrn]; simp [Qudit]))
        let e0 : W3 ≃ₗ[ℂ] Qudit 3 := LinearEquiv.ofBijective π0 hbij0
        let T : Qudit 3 →ₗ[ℂ] Qudit 3 := π1.comp e0.symm.toLinearMap
        -- For every `x : Qudit 3`, `skewMat3_c x * (e0.symm x) ∈ SW` has col 0 = `0` and col 1 = `cross3_c x (T x)`!
        let W_cross : Submodule ℂ (Qudit 3) :=
          Submodule.span ℂ {y : Qudit 3 | ∃ x : Qudit 3, y = cross3_c x (T x)}
        -- Show `dim W_cross ≤ 1` (since `SW` projects onto ALL of `ℂ³` on col 0, dim 3, and `dim SW ≤ 4`)!
        have hWcross_le1 : Module.finrank ℂ W_cross ≤ 1 := by
          let p0_mat : SW →ₗ[ℂ] Qudit 3 :=
            { toFun := fun M i => M.val i 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          have hp0_surj : Function.Surjective p0_mat := by
            -- Since `∀ x z, skewMat3_c z *ᵥ x ∈ range p0_mat`, and `so₃ * ℂ³ = ℂ³`, `range p0_mat = ⊤`!
            rw [← LinearMap.range_eq_top, eq_top_iff]; intro y _
            -- Every basis vector `e_k` is `cross3_c e_a e_b`:
            have hmem_cross : ∀ z x : Qudit 3, cross3_c z x ∈ LinearMap.range p0_mat := fun z x => by
              refine ⟨⟨skewMat3_c z * (e0.symm x).val, Submodule.subset_span ⟨z, (e0.symm x).val, (e0.symm x).2, rfl⟩⟩, ?_⟩
              ext i
              have hx : (fun j => (e0.symm x).val j 0) = x := e0.apply_symm_apply x
              have h1 := congr_fun (skewMat3_c_mulVec z x) i
              change (skewMat3_c z * (e0.symm x).val) i 0 = cross3_c z x i
              rw [Matrix.mul_apply, ← h1]; simp only [Matrix.mulVec, dotProduct]
              refine Finset.sum_congr rfl fun j _ => by rw [← congr_fun hx j]
            have he0 : Pi.single (0 : Fin 3) (1 : ℂ) ∈ LinearMap.range p0_mat := by
              convert hmem_cross ![0, 1, 0] ![0, 0, 1] using 1; ext i; fin_cases i <;> simp [cross3_c]
            have he1 : Pi.single (1 : Fin 3) (1 : ℂ) ∈ LinearMap.range p0_mat := by
              convert hmem_cross ![0, 0, 1] ![1, 0, 0] using 1; ext i; fin_cases i <;> simp [cross3_c]
            have he2 : Pi.single (2 : Fin 3) (1 : ℂ) ∈ LinearMap.range p0_mat := by
              convert hmem_cross ![1, 0, 0] ![0, 1, 0] using 1; ext i; fin_cases i <;> simp [cross3_c]
            have hy : y = y 0 • Pi.single 0 1 + y 1 • Pi.single 1 1 + y 2 • Pi.single 2 1 := by
              ext i; fin_cases i <;> simp
            rw [hy]
            exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1))
              (Submodule.smul_mem _ _ he2)
          have hker_p0_le1 : Module.finrank ℂ (LinearMap.ker p0_mat) ≤ 1 := by
            have hrn := LinearMap.finrank_range_add_finrank_ker p0_mat
            rw [LinearMap.range_eq_top.mpr hp0_surj, finrank_top] at hrn
            have h3 : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
            omega
          let p1_ker : LinearMap.ker p0_mat →ₗ[ℂ] Qudit 3 :=
            { toFun := fun M i => M.val.val i 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          have hW_le : W_cross ≤ LinearMap.range p1_ker := by
            dsimp only [W_cross]; rw [Submodule.span_le]; rintro _ ⟨x, rfl⟩
            let M : SW := ⟨skewMat3_c x * (e0.symm x).val, Submodule.subset_span ⟨x, (e0.symm x).val, (e0.symm x).2, rfl⟩⟩
            have hM_ker : M ∈ LinearMap.ker p0_mat := by
              rw [LinearMap.mem_ker]; ext i
              have hx : (fun j => (e0.symm x).val j 0) = x := e0.apply_symm_apply x
              have h1 := congr_fun (skewMat3_c_mulVec x x) i
              have hself : cross3_c x x = 0 := by ext k; fin_cases k <;> simp [cross3_c] <;> ring
              rw [hself] at h1
              simp only [Pi.zero_apply] at h1
              change (skewMat3_c x * (e0.symm x).val) i 0 = 0
              rw [Matrix.mul_apply, ← h1]; simp only [Matrix.mulVec, dotProduct]
              refine Finset.sum_congr rfl fun j _ => by rw [← congr_fun hx j]
            refine ⟨⟨M, hM_ker⟩, ?_⟩; ext i
            have hTx : (fun j => (e0.symm x).val j 1) = T x := rfl
            have h1 := congr_fun (skewMat3_c_mulVec x (T x)) i
            change (skewMat3_c x * (e0.symm x).val) i 1 = cross3_c x (T x) i
            rw [Matrix.mul_apply, ← h1]; simp only [Matrix.mulVec, dotProduct]
            refine Finset.sum_congr rfl fun j _ => by rw [← congr_fun hTx j]
          exact (Submodule.finrank_mono hW_le).trans ((LinearMap.finrank_range_le p1_ker).trans hker_p0_le1)
        -- `dim W_cross ≤ 1` forces `cross3_c x (T x) = 0` for EVERY `x : Qudit 3`!
        have hcross_zero : ∀ x : Qudit 3, cross3_c x (T x) = 0 := by
          by_cases hbot : W_cross = ⊥
          · intro x; have hm : cross3_c x (T x) ∈ W_cross := Submodule.subset_span ⟨x, rfl⟩
            rwa [hbot, Submodule.mem_bot] at hm
          · obtain ⟨n₀, hn₀_mem, hn₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
            have hW_eq : Submodule.span ℂ ({n₀} : Set (Qudit 3)) = W_cross := by
              apply Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hn₀_mem))
              rw [finrank_span_singleton hn₀_ne]
              have hpos : 0 < Module.finrank ℂ W_cross := by
                rw [Module.finrank_pos_iff]
                exact ⟨⟨⟨n₀, hn₀_mem⟩, 0, fun e => hn₀_ne (congr_arg Subtype.val e)⟩⟩
              omega
            have hprop : ∀ x : Qudit 3, ∃ q : ℂ, cross3_c x (T x) = q • n₀ := fun x => by
              have hm : cross3_c x (T x) ∈ Submodule.span ℂ ({n₀} : Set _) := hW_eq.symm ▸ Submodule.subset_span ⟨x, rfl⟩
              rw [Submodule.mem_span_singleton] at hm; rcases hm with ⟨q, hq⟩; exact ⟨q, hq.symm⟩
            choose q hq using hprop
            -- For every `x`, `x ⬝ᵥ cross3_c x (T x) = 0`, so `q x * (x ⬝ᵥ n₀) = 0`!
            have hqn : ∀ x : Qudit 3, q x * (x ⬝ᵥ n₀) = 0 := fun x => by
              have hdot0 : x ⬝ᵥ cross3_c x (T x) = 0 := by
                simp only [dotProduct, Fin.sum_univ_three, cross3_c, Matrix.cons_val_zero,
                  Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
              rw [hq x, dotProduct_smul, smul_eq_mul] at hdot0; linear_combination hdot0
            -- Pick `z₀` with `z₀ ⬝ᵥ n₀ ≠ 0` (since `n₀ ≠ 0`), then `q x = 0` for all `x`!
            have hex_z : ∃ z₀ : Qudit 3, z₀ ⬝ᵥ n₀ ≠ 0 := by
              have hex_i : ∃ i : Fin 3, n₀ i ≠ 0 := by by_contra hall; push Not at hall; exact hn₀_ne (funext hall)
              rcases hex_i with ⟨i, hi⟩; exact ⟨Pi.single i 1, by simpa [dotProduct, Pi.single_apply] using hi⟩
            rcases hex_z with ⟨z₀, hz₀⟩
            intro x
            by_cases hxn : x ⬝ᵥ n₀ ≠ 0
            · rw [hq x, (mul_eq_zero.mp (hqn x)).resolve_right hxn, zero_smul]
            · push Not at hxn
              -- Along `z₀ + s • x`, `(z₀ + s • x) ⬝ᵥ n₀ = z₀ ⬝ᵥ n₀ ≠ 0` for ALL `s : ℂ`!
              -- So `cross3_c (z₀ + s • x) (T (z₀ + s • x)) = 0` for `s = 0, 1, -1`, forcing `cross3_c x (T x) = 0`!
              have hvan : ∀ s : ℂ, cross3_c (z₀ + s • x) (T (z₀ + s • x)) = 0 := fun s => by
                have hdn : (z₀ + s • x) ⬝ᵥ n₀ ≠ 0 := by
                  rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hxn, mul_zero, add_zero]; exact hz₀
                rw [hq (z₀ + s • x), (mul_eq_zero.mp (hqn (z₀ + s • x))).resolve_right hdn, zero_smul]
              have h0 := hvan 0; have h1 := hvan 1; have hm1 := hvan (-1)
              ext i
              have e0 := congr_fun h0 i; have e1 := congr_fun h1 i; have em1 := congr_fun hm1 i
              fin_cases i <;>
                simp [cross3_c] at e0 e1 em1 ⊢ <;>
                exact (mul_eq_zero.mp (show (2 : ℂ) * _ = 0 by linear_combination e1 + em1 - 2 * e0)).resolve_left two_ne_zero
        -- `∀ x, cross3_c x (T x) = 0` forces `T x = λ • x` (`λ = (T e₀) 0`)!
        let lam : ℂ := T ![1, 0, 0] 0
        have hT_eq : ∀ x : Qudit 3, T x = lam • x := by
          let TM : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => T (Pi.single j 1) i
          have hTM : ∀ x : Qudit 3, TM *ᵥ x = T x := fun x => by
            have hx : x = ∑ j : Fin 3, x j • Pi.single j (1 : ℂ) := by ext i; simp [Finset.sum_apply, Pi.single_apply]
            conv_rhs => rw [hx, map_sum]
            ext i; simp only [TM, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
              map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
          have hcr : ∀ x : Qudit 3, cross3_c x (TM *ᵥ x) = 0 := fun x => by rw [hTM]; exact hcross_zero x
          have he0 := hcr ![1, 0, 0]; have he1 := hcr ![0, 1, 0]; have he2 := hcr ![0, 0, 1]
          have he01 := hcr ![1, 1, 0]; have he02 := hcr ![1, 0, 1]
          have h10 : TM 1 0 = 0 := by simpa [cross3_c, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun he0 2
          have h20 : TM 2 0 = 0 := by have := congr_fun he0 1; simp [cross3_c, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this; exact this
          have h01 : TM 0 1 = 0 := by have := congr_fun he1 2; simp [cross3_c, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this; exact this
          have h21 : TM 2 1 = 0 := by simpa [cross3_c, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun he1 0
          have h02 : TM 0 2 = 0 := by simpa [cross3_c, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun he2 1
          have h12 : TM 1 2 = 0 := by have := congr_fun he2 0; simp [cross3_c, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this; exact this
          have h11 : TM 1 1 = TM 0 0 := by
            have := congr_fun he01 2; simp [cross3_c, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h01, h10] at this; linear_combination this
          have h22 : TM 2 2 = TM 0 0 := by
            have := congr_fun he02 1; simp [cross3_c, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h02, h20] at this; linear_combination -this
          have hlam : TM 0 0 = lam := by
            have heq : (Pi.single 0 (1 : ℂ) : Qudit 3) = ![1, 0, 0] := by ext i; fin_cases i <;> simp
            change T (Pi.single 0 1) 0 = T ![1, 0, 0] 0
            rw [heq]
          intro x; rw [← hTM x]; ext i; fin_cases i <;>
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h01, h02, h10, h12, h20, h21, h11, h22, hlam]
        refine ⟨lam, -1, Or.inr (by norm_num), fun A hA i => ?_⟩
        have hT1 : T (π0 ⟨A, hA⟩) = π1 ⟨A, hA⟩ := by
          change π1 (e0.symm (e0 ⟨A, hA⟩)) = π1 ⟨A, hA⟩; rw [e0.symm_apply_apply]
        have hi := congr_fun (hT_eq (π0 ⟨A, hA⟩)) i
        rw [hT1] at hi; simp only [π0, π1, LinearMap.coe_mk, Pi.smul_apply, smul_eq_mul] at hi
        linear_combination -hi
      · by_cases hker1 : LinearMap.ker π1 = ⊥
        · -- Symmetric case: `π1` is an isomorphism! Same proof swapping columns 0 and 1!
          have hbij1 : Function.Bijective π1 := by
            have hinj : Function.Injective π1 := LinearMap.ker_eq_bot.mp hker1
            refine ⟨hinj, ?_⟩
            have hrn := LinearMap.finrank_range_add_finrank_ker π1
            rw [hker1, finrank_bot, add_zero, hdimW3] at hrn
            exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by rw [hrn]; simp [Qudit]))
          let e1 : W3 ≃ₗ[ℂ] Qudit 3 := LinearEquiv.ofBijective π1 hbij1
          let T : Qudit 3 →ₗ[ℂ] Qudit 3 := π0.comp e1.symm.toLinearMap
          let W_cross : Submodule ℂ (Qudit 3) :=
            Submodule.span ℂ {y : Qudit 3 | ∃ x : Qudit 3, y = cross3_c x (T x)}
          have hWcross_le1 : Module.finrank ℂ W_cross ≤ 1 := by
            let p1_mat : SW →ₗ[ℂ] Qudit 3 :=
              { toFun := fun M i => M.val i 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
            have hp1_surj : Function.Surjective p1_mat := by
              rw [← LinearMap.range_eq_top, eq_top_iff]; intro y _
              have hmem_cross : ∀ z x : Qudit 3, cross3_c z x ∈ LinearMap.range p1_mat := fun z x => by
                refine ⟨⟨skewMat3_c z * (e1.symm x).val, Submodule.subset_span ⟨z, (e1.symm x).val, (e1.symm x).2, rfl⟩⟩, ?_⟩
                ext i
                have hx : (fun j => (e1.symm x).val j 1) = x := e1.apply_symm_apply x
                have h1 := congr_fun (skewMat3_c_mulVec z x) i
                change (skewMat3_c z * (e1.symm x).val) i 1 = cross3_c z x i
                rw [Matrix.mul_apply, ← h1]; simp only [Matrix.mulVec, dotProduct]
                refine Finset.sum_congr rfl fun j _ => by rw [← congr_fun hx j]
              have he0 : Pi.single (0 : Fin 3) (1 : ℂ) ∈ LinearMap.range p1_mat := by
                convert hmem_cross ![0, 1, 0] ![0, 0, 1] using 1; ext i; fin_cases i <;> simp [cross3_c]
              have he1 : Pi.single (1 : Fin 3) (1 : ℂ) ∈ LinearMap.range p1_mat := by
                convert hmem_cross ![0, 0, 1] ![1, 0, 0] using 1; ext i; fin_cases i <;> simp [cross3_c]
              have he2 : Pi.single (2 : Fin 3) (1 : ℂ) ∈ LinearMap.range p1_mat := by
                convert hmem_cross ![1, 0, 0] ![0, 1, 0] using 1; ext i; fin_cases i <;> simp [cross3_c]
              have hy : y = y 0 • Pi.single 0 1 + y 1 • Pi.single 1 1 + y 2 • Pi.single 2 1 := by
                ext i; fin_cases i <;> simp
              rw [hy]
              exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1))
                (Submodule.smul_mem _ _ he2)
            have hker_p1_le1 : Module.finrank ℂ (LinearMap.ker p1_mat) ≤ 1 := by
              have hrn := LinearMap.finrank_range_add_finrank_ker p1_mat
              rw [LinearMap.range_eq_top.mpr hp1_surj, finrank_top] at hrn
              have h3 : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
              omega
            let p0_ker : LinearMap.ker p1_mat →ₗ[ℂ] Qudit 3 :=
              { toFun := fun M i => M.val.val i 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
            have hW_le : W_cross ≤ LinearMap.range p0_ker := by
              dsimp only [W_cross]; rw [Submodule.span_le]; rintro _ ⟨x, rfl⟩
              let M : SW := ⟨skewMat3_c x * (e1.symm x).val, Submodule.subset_span ⟨x, (e1.symm x).val, (e1.symm x).2, rfl⟩⟩
              have hM_ker : M ∈ LinearMap.ker p1_mat := by
                rw [LinearMap.mem_ker]; ext i
                have hx : (fun j => (e1.symm x).val j 1) = x := e1.apply_symm_apply x
                have h1 := congr_fun (skewMat3_c_mulVec x x) i
                have hself : cross3_c x x = 0 := by ext k; fin_cases k <;> simp [cross3_c] <;> ring
                rw [hself] at h1; simp only [Pi.zero_apply] at h1
                change (skewMat3_c x * (e1.symm x).val) i 1 = 0
                rw [Matrix.mul_apply, ← h1]; simp only [Matrix.mulVec, dotProduct]
                refine Finset.sum_congr rfl fun j _ => by rw [← congr_fun hx j]
              refine ⟨⟨M, hM_ker⟩, ?_⟩; ext i
              have hTx : (fun j => (e1.symm x).val j 0) = T x := rfl
              have h1 := congr_fun (skewMat3_c_mulVec x (T x)) i
              change (skewMat3_c x * (e1.symm x).val) i 0 = cross3_c x (T x) i
              rw [Matrix.mul_apply, ← h1]; simp only [Matrix.mulVec, dotProduct]
              refine Finset.sum_congr rfl fun j _ => by rw [← congr_fun hTx j]
            exact (Submodule.finrank_mono hW_le).trans ((LinearMap.finrank_range_le p0_ker).trans hker_p1_le1)
          have hcross_zero : ∀ x : Qudit 3, cross3_c x (T x) = 0 := by
            by_cases hbot : W_cross = ⊥
            · intro x; have hm : cross3_c x (T x) ∈ W_cross := Submodule.subset_span ⟨x, rfl⟩
              rwa [hbot, Submodule.mem_bot] at hm
            · obtain ⟨n₀, hn₀_mem, hn₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
              have hW_eq : Submodule.span ℂ ({n₀} : Set (Qudit 3)) = W_cross := by
                apply Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hn₀_mem))
                rw [finrank_span_singleton hn₀_ne]
                have hpos : 0 < Module.finrank ℂ W_cross := by
                  rw [Module.finrank_pos_iff]
                  exact ⟨⟨⟨n₀, hn₀_mem⟩, 0, fun e => hn₀_ne (congr_arg Subtype.val e)⟩⟩
                omega
              have hprop : ∀ x : Qudit 3, ∃ q : ℂ, cross3_c x (T x) = q • n₀ := fun x => by
                have hm : cross3_c x (T x) ∈ Submodule.span ℂ ({n₀} : Set _) := hW_eq.symm ▸ Submodule.subset_span ⟨x, rfl⟩
                rw [Submodule.mem_span_singleton] at hm; rcases hm with ⟨q, hq⟩; exact ⟨q, hq.symm⟩
              choose q hq using hprop
              have hqn : ∀ x : Qudit 3, q x * (x ⬝ᵥ n₀) = 0 := fun x => by
                have hdot0 : x ⬝ᵥ cross3_c x (T x) = 0 := by
                  simp only [dotProduct, Fin.sum_univ_three, cross3_c, Matrix.cons_val_zero,
                    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
                rw [hq x, dotProduct_smul, smul_eq_mul] at hdot0; linear_combination hdot0
              have hex_z : ∃ z₀ : Qudit 3, z₀ ⬝ᵥ n₀ ≠ 0 := by
                have hex_i : ∃ i : Fin 3, n₀ i ≠ 0 := by by_contra hall; push Not at hall; exact hn₀_ne (funext hall)
                rcases hex_i with ⟨i, hi⟩; exact ⟨Pi.single i 1, by simpa [dotProduct, Pi.single_apply] using hi⟩
              rcases hex_z with ⟨z₀, hz₀⟩
              intro x
              by_cases hxn : x ⬝ᵥ n₀ ≠ 0
              · rw [hq x, (mul_eq_zero.mp (hqn x)).resolve_right hxn, zero_smul]
              · push Not at hxn
                have hvan : ∀ s : ℂ, cross3_c (z₀ + s • x) (T (z₀ + s • x)) = 0 := fun s => by
                  have hdn : (z₀ + s • x) ⬝ᵥ n₀ ≠ 0 := by
                    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hxn, mul_zero, add_zero]; exact hz₀
                  rw [hq (z₀ + s • x), (mul_eq_zero.mp (hqn (z₀ + s • x))).resolve_right hdn, zero_smul]
                have h0 := hvan 0; have h1 := hvan 1; have hm1 := hvan (-1)
                ext i
                have e0 := congr_fun h0 i; have e1 := congr_fun h1 i; have em1 := congr_fun hm1 i
                fin_cases i <;>
                  simp [cross3_c] at e0 e1 em1 ⊢ <;>
                  exact (mul_eq_zero.mp (show (2 : ℂ) * _ = 0 by linear_combination e1 + em1 - 2 * e0)).resolve_left two_ne_zero
          let lam : ℂ := T ![1, 0, 0] 0
          have hT_eq : ∀ x : Qudit 3, T x = lam • x := by
            let TM : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => T (Pi.single j 1) i
            have hTM : ∀ x : Qudit 3, TM *ᵥ x = T x := fun x => by
              have hx : x = ∑ j : Fin 3, x j • Pi.single j (1 : ℂ) := by ext i; simp [Finset.sum_apply, Pi.single_apply]
              conv_rhs => rw [hx, map_sum]
              ext i; simp only [TM, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
                map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
            have hcr : ∀ x : Qudit 3, cross3_c x (TM *ᵥ x) = 0 := fun x => by rw [hTM]; exact hcross_zero x
            have he0 := hcr ![1, 0, 0]; have he1 := hcr ![0, 1, 0]; have he2 := hcr ![0, 0, 1]
            have he01 := hcr ![1, 1, 0]; have he02 := hcr ![1, 0, 1]
            have h10 : TM 1 0 = 0 := by simpa [cross3_c, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun he0 2
            have h20 : TM 2 0 = 0 := by have := congr_fun he0 1; simp [cross3_c, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this; exact this
            have h01 : TM 0 1 = 0 := by have := congr_fun he1 2; simp [cross3_c, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this; exact this
            have h21 : TM 2 1 = 0 := by simpa [cross3_c, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun he1 0
            have h02 : TM 0 2 = 0 := by simpa [cross3_c, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun he2 1
            have h12 : TM 1 2 = 0 := by have := congr_fun he2 0; simp [cross3_c, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this; exact this
            have h11 : TM 1 1 = TM 0 0 := by
              have := congr_fun he01 2; simp [cross3_c, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h01, h10] at this; linear_combination this
            have h22 : TM 2 2 = TM 0 0 := by
              have := congr_fun he02 1; simp [cross3_c, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h02, h20] at this; linear_combination -this
            have hlam : TM 0 0 = lam := by
              have heq : (Pi.single 0 (1 : ℂ) : Qudit 3) = ![1, 0, 0] := by ext i; fin_cases i <;> simp
              change T (Pi.single 0 1) 0 = T ![1, 0, 0] 0
              rw [heq]
            intro x; rw [← hTM x]; ext i; fin_cases i <;>
              simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h01, h02, h10, h12, h20, h21, h11, h22, hlam]
          refine ⟨-1, lam, Or.inl (by norm_num), fun A hA i => ?_⟩
          have hT0 : T (π1 ⟨A, hA⟩) = π0 ⟨A, hA⟩ := by
            change π0 (e1.symm (e1 ⟨A, hA⟩)) = π0 ⟨A, hA⟩; rw [e1.symm_apply_apply]
          have hi := congr_fun (hT_eq (π1 ⟨A, hA⟩)) i
          rw [hT0] at hi; simp only [π0, π1, LinearMap.coe_mk, Pi.smul_apply, smul_eq_mul] at hi
          linear_combination -hi
        · -- Both `ker π0 ≠ ⊥` and `ker π1 ≠ ⊥`: `[v0, 0, 0]` and `[0, v1, 0]` force `dim W3 ≤ 2`, contradiction!
          exfalso
          obtain ⟨A1, hA1_ker, hA1_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker0
          obtain ⟨A0, hA0_ker, hA0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker1
          let v0 : Qudit 3 := fun i => A0.val i 0
          let v1 : Qudit 3 := fun i => A1.val i 1
          have hv0_ne : v0 ≠ 0 := fun h0 => hA0_ne (Subtype.ext (by
            ext i j; fin_cases j
            · exact congr_fun h0 i
            · exact congr_fun hA0_ker i
            · exact hW3_col2 A0.val A0.2 i))
          have hv1_ne : v1 ≠ 0 := fun h0 => hA1_ne (Subtype.ext (by
            ext i j; fin_cases j
            · exact congr_fun hA1_ker i
            · exact congr_fun h0 i
            · exact hW3_col2 A1.val A1.2 i))
          -- `S0 := { [so₃*v0, 0, 0] }` (dim 2) and `S1 := { [0, so₃*v1, 0] }` (dim 2) are disjoint inside `SW` (dim ≤ 4)!
          let emb0 : Qudit 3 →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
            { toFun := fun u => Matrix.of fun i j => if j = 0 then u i else 0
              map_add' := fun _ _ => by ext i j; by_cases hj : j = 0 <;> simp [hj]
              map_smul' := fun _ _ => by ext i j; by_cases hj : j = 0 <;> simp [hj] }
          let emb1 : Qudit 3 →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
            { toFun := fun u => Matrix.of fun i j => if j = 1 then u i else 0
              map_add' := fun _ _ => by ext i j; by_cases hj : j = 1 <;> simp [hj]
              map_smul' := fun _ _ => by ext i j; by_cases hj : j = 1 <;> simp [hj] }
          have hemb0_inj : Function.Injective emb0 := fun u₁ u₂ h => by ext i; simpa [emb0] using congr_fun (congr_fun h i) 0
          have hemb1_inj : Function.Injective emb1 := fun u₁ u₂ h => by ext i; simpa [emb1] using congr_fun (congr_fun h i) 1
          let U0 := Submodule.span ℂ {u : Qudit 3 | ∃ x : Qudit 3, u = skewMat3_c x *ᵥ v0}
          let U1 := Submodule.span ℂ {u : Qudit 3 | ∃ x : Qudit 3, u = skewMat3_c x *ᵥ v1}
          let M0 := U0.map emb0; let M1 := U1.map emb1
          have hM0_dim : Module.finrank ℂ M0 = 2 := by
            rw [← (Submodule.equivMapOfInjective emb0 hemb0_inj U0).finrank_eq]; exact finrank_so3_mulVec v0 hv0_ne
          have hM1_dim : Module.finrank ℂ M1 = 2 := by
            rw [← (Submodule.equivMapOfInjective emb1 hemb1_inj U1).finrank_eq]; exact finrank_so3_mulVec v1 hv1_ne
          have hM0_le : M0 ≤ SW := by
            dsimp only [M0, U0]
            rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
            have heq : emb0 (skewMat3_c x *ᵥ v0) = skewMat3_c x * A0.val := by
              ext i j; fin_cases j
              · simp [emb0, Matrix.mul_apply, Matrix.mulVec, dotProduct, v0]
              · have h1 : ∀ k, A0.val k 1 = 0 := fun k => congr_fun hA0_ker k
                simp [emb0, Matrix.mul_apply, h1]
              · have h2 : ∀ k, A0.val k 2 = 0 := fun k => hW3_col2 A0.val A0.2 k
                simp [emb0, Matrix.mul_apply, h2]
            rw [heq]; exact Submodule.subset_span ⟨x, A0.val, A0.2, rfl⟩
          have hM1_le : M1 ≤ SW := by
            dsimp only [M1, U1]
            rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
            have heq : emb1 (skewMat3_c x *ᵥ v1) = skewMat3_c x * A1.val := by
              ext i j; fin_cases j
              · have h0 : ∀ k, A1.val k 0 = 0 := fun k => congr_fun hA1_ker k
                simp [emb1, Matrix.mul_apply, h0]
              · simp [emb1, Matrix.mul_apply, Matrix.mulVec, dotProduct, v1]
              · have h2 : ∀ k, A1.val k 2 = 0 := fun k => hW3_col2 A1.val A1.2 k
                simp [emb1, Matrix.mul_apply, h2]
            rw [heq]; exact Submodule.subset_span ⟨x, A1.val, A1.2, rfl⟩
          have hdisj : M0 ⊓ M1 = ⊥ := by
            rw [eq_bot_iff]; rintro M ⟨⟨u0, _, rfl⟩, ⟨u1, _, hEq⟩⟩
            rw [Submodule.mem_bot]; ext i j; fin_cases j
            · have := congr_fun (congr_fun hEq i) 0; simp [emb0, emb1] at this ⊢; exact this.symm
            · simp [emb0]
            · simp [emb0]
          have hSW_eq : M0 ⊔ M1 = SW := by
            apply Submodule.eq_of_le_of_finrank_le (sup_le hM0_le hM1_le)
            have hsum := Submodule.finrank_sup_add_finrank_inf_eq M0 M1
            rw [hdisj, finrank_bot, add_zero, hM0_dim, hM1_dim] at hsum; omega
          -- Hence EVERY `A ∈ W3` has `so₃ * (col 0 of A) ≤ U0 = {v0}^⊥` and `so₃ * (col 1 of A) ≤ U1 = {v1}^⊥`,
          -- forcing `col 0 of A ∈ span {v0}` and `col 1 of A ∈ span {v1}`, so `dim W3 ≤ 2 < 3`!
          have hW3_le2 : W3 ≤ Submodule.span ℂ ({A0.val, A1.val} : Set _) := by
            intro A hA
            have hcol0_in : (fun i => A i 0) ∈ Submodule.span ℂ ({v0} : Set (Qudit 3)) := by
              -- For every `x`, `skewMat3_c x *ᵥ (col0 A) ∈ U0`, hence `cross3_c x (col0 A) ⬝ᵥ v0 = 0`,
              -- which means `v0 × (col0 A) = 0`, so `col0 A ∈ span {v0}`!
              have hdot0 : ∀ u ∈ U0, u ⬝ᵥ v0 = 0 := fun u hu => by
                refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
                · rintro _ ⟨x, rfl⟩; rw [skewMat3_c_mulVec]
                  simp only [dotProduct, Fin.sum_univ_three, cross3_c, Matrix.cons_val_zero,
                    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
                · simp
                · intro _ _ _ _ h1 h2; rw [add_dotProduct, h1, h2, add_zero]
                · intro _ _ _ h1; rw [smul_dotProduct, h1, smul_zero]
              have hcol0_U0 : ∀ x : Qudit 3, skewMat3_c x *ᵥ (fun i => A i 0) ∈ U0 := fun x => by
                have hm : skewMat3_c x * A ∈ M0 ⊔ M1 := hSW_eq.symm ▸ Submodule.subset_span ⟨x, A, hA, rfl⟩
                rcases Submodule.mem_sup.mp hm with ⟨_, ⟨u0, hu0, rfl⟩, _, ⟨u1, _, rfl⟩, hsum⟩
                have heq : skewMat3_c x *ᵥ (fun i => A i 0) = u0 := by
                  ext i; have h1 := congr_fun (congr_fun hsum i) 0
                  simpa [emb0, emb1, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h1.symm
                rwa [heq]
              have hcr : cross3_c (fun i => A i 0) v0 = 0 := by
                ext k
                have h1 := hdot0 _ (hcol0_U0 (Pi.single k 1))
                rw [skewMat3_c_mulVec] at h1
                fin_cases k <;>
                  simp [dotProduct, Fin.sum_univ_three, cross3_c] at h1 ⊢ <;>
                  linear_combination h1
              have h0 := congr_fun hcr 0; have h1 := congr_fun hcr 1; have h2 := congr_fun hcr 2
              simp only [cross3_c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply] at h0 h1 h2
              rw [Submodule.mem_span_singleton]
              by_cases hw0 : v0 0 ≠ 0
              · refine ⟨A 0 0 / v0 0, ?_⟩; ext i; fin_cases i
                · simp; field_simp [hw0]
                · simp; field_simp [hw0]; linear_combination h2
                · simp; field_simp [hw0]; linear_combination -h1
              · push Not at hw0
                by_cases hw1 : v0 1 ≠ 0
                · refine ⟨A 1 0 / v0 1, ?_⟩; ext i; fin_cases i
                  · simp [hw0]; rw [hw0, mul_zero, sub_zero] at h2; exact (mul_eq_zero.mp h2).resolve_right hw1 |>.symm
                  · simp; field_simp [hw1]
                  · simp; field_simp [hw1]; linear_combination h0
                · push Not at hw1
                  have hw2 : v0 2 ≠ 0 := fun h => hv0_ne (by ext i; fin_cases i; exact hw0; exact hw1; exact h)
                  refine ⟨A 2 0 / v0 2, ?_⟩; ext i; fin_cases i
                  · simp [hw0]; rw [hw0, mul_zero, zero_sub, neg_eq_zero] at h1; exact (mul_eq_zero.mp h1).resolve_right hw2 |>.symm
                  · simp [hw1]; rw [hw1, mul_zero, sub_zero] at h0; exact (mul_eq_zero.mp h0).resolve_right hw2 |>.symm
                  · simp; field_simp [hw2]
            have hcol1_in : (fun i => A i 1) ∈ Submodule.span ℂ ({v1} : Set (Qudit 3)) := by
              have hdot1 : ∀ u ∈ U1, u ⬝ᵥ v1 = 0 := fun u hu => by
                refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
                · rintro _ ⟨x, rfl⟩; rw [skewMat3_c_mulVec]
                  simp only [dotProduct, Fin.sum_univ_three, cross3_c, Matrix.cons_val_zero,
                    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
                · simp
                · intro _ _ _ _ h1 h2; rw [add_dotProduct, h1, h2, add_zero]
                · intro _ _ _ h1; rw [smul_dotProduct, h1, smul_zero]
              have hcol1_U1 : ∀ x : Qudit 3, skewMat3_c x *ᵥ (fun i => A i 1) ∈ U1 := fun x => by
                have hm : skewMat3_c x * A ∈ M0 ⊔ M1 := hSW_eq.symm ▸ Submodule.subset_span ⟨x, A, hA, rfl⟩
                rcases Submodule.mem_sup.mp hm with ⟨_, ⟨u0, _, rfl⟩, _, ⟨u1, hu1, rfl⟩, hsum⟩
                have heq : skewMat3_c x *ᵥ (fun i => A i 1) = u1 := by
                  ext i; have h1 := congr_fun (congr_fun hsum i) 1
                  simpa [emb0, emb1, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h1.symm
                rwa [heq]
              have hcr : cross3_c (fun i => A i 1) v1 = 0 := by
                ext k
                have h1 := hdot1 _ (hcol1_U1 (Pi.single k 1))
                rw [skewMat3_c_mulVec] at h1
                fin_cases k <;>
                  simp [dotProduct, Fin.sum_univ_three, cross3_c] at h1 ⊢ <;>
                  linear_combination h1
              have h0 := congr_fun hcr 0; have h1 := congr_fun hcr 1; have h2 := congr_fun hcr 2
              simp only [cross3_c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply] at h0 h1 h2
              rw [Submodule.mem_span_singleton]
              by_cases hw0 : v1 0 ≠ 0
              · refine ⟨A 0 1 / v1 0, ?_⟩; ext i; fin_cases i
                · simp; field_simp [hw0]
                · simp; field_simp [hw0]; linear_combination h2
                · simp; field_simp [hw0]; linear_combination -h1
              · push Not at hw0
                by_cases hw1 : v1 1 ≠ 0
                · refine ⟨A 1 1 / v1 1, ?_⟩; ext i; fin_cases i
                  · simp [hw0]; rw [hw0, mul_zero, sub_zero] at h2; exact (mul_eq_zero.mp h2).resolve_right hw1 |>.symm
                  · simp; field_simp [hw1]
                  · simp; field_simp [hw1]; linear_combination h0
                · push Not at hw1
                  have hw2 : v1 2 ≠ 0 := fun h => hv1_ne (by ext i; fin_cases i; exact hw0; exact hw1; exact h)
                  refine ⟨A 2 1 / v1 2, ?_⟩; ext i; fin_cases i
                  · simp [hw0]; rw [hw0, mul_zero, zero_sub, neg_eq_zero] at h1; exact (mul_eq_zero.mp h1).resolve_right hw2 |>.symm
                  · simp [hw1]; rw [hw1, mul_zero, sub_zero] at h0; exact (mul_eq_zero.mp h0).resolve_right hw2 |>.symm
                  · simp; field_simp [hw2]
            rw [Submodule.mem_span_singleton] at hcol0_in hcol1_in
            rcases hcol0_in with ⟨c0, hc0⟩; rcases hcol1_in with ⟨c1, hc1⟩
            have hA_eq : A = c0 • A0.val + c1 • A1.val := by
              ext i j; fin_cases j
              · change A i 0 = (c0 • A0.val + c1 • A1.val) i 0
                have h0 : c0 * A0.val i 0 = A i 0 := congr_fun hc0 i
                have h1 : A1.val i 0 = 0 := congr_fun hA1_ker i
                rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, h0, h1, mul_zero, add_zero]
              · change A i 1 = (c0 • A0.val + c1 • A1.val) i 1
                have h0 : A0.val i 1 = 0 := congr_fun hA0_ker i
                have h1 : c1 * A1.val i 1 = A i 1 := congr_fun hc1 i
                rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, h0, h1, mul_zero, zero_add]
              · simp [hW3_col2 A hA i, hW3_col2 A0.val A0.2 i, hW3_col2 A1.val A1.2 i]
            rw [hA_eq]
            exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
          have hle2 : Module.finrank ℂ W3 ≤ 2 := by
            calc Module.finrank ℂ W3 ≤ Module.finrank ℂ (Submodule.span ℂ ({A0.val, A1.val} : Set _)) :=
                  Submodule.finrank_mono hW3_le2
              _ ≤ ({A0.val, A1.val} : Finset _).card := by simpa using finrank_span_le_card ({A0.val, A1.val} : Set _)
              _ ≤ 2 := Finset.card_le_two
          omega
    -- Extract the single row `r` from `α * A i 0 + β * A i 1 = 0` and `A i 2 = 0`!
    rcases hcol_dep with ⟨α, β, hαβ, hdep⟩
    let r_W : Fin 3 → ℂ := ![-β, α, 0]
    have hrW_ne : r_W ≠ 0 := by
      intro h0; rcases hαβ with hα | hβ
      · exact hα (congr_fun h0 1)
      · exact hβ (neg_eq_zero.mp (congr_fun h0 0))
    let r : Fin 3 → ℂ := (Q⁻¹)ᵀ *ᵥ r_W
    have hr_ne : r ≠ 0 := by
      intro h0; apply hrW_ne
      have h1 := congr_arg (Qᵀ *ᵥ ·) h0
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
        Matrix.nonsing_inv_mul _ hQ_unit, Matrix.transpose_one, Matrix.one_mulVec] at h1
      exact h1
    refine ⟨r, hr_ne, fun B hB => ?_⟩
    let A := B * Q
    have hA : A ∈ W3 := ⟨B, hB, rfl⟩
    have hA_fac : ∃ v : Fin 3 → ℂ, ∀ i j : Fin 3, A i j = v i * r_W j := by
      rcases hαβ with hα | hβ
      · refine ⟨fun i => α⁻¹ * A i 1, fun i j => ?_⟩
        fin_cases j
        · simp [r_W]; have h1 := hdep A hA i; field_simp [hα]; linear_combination h1
        · simp [r_W]; field_simp [hα]
        · simp [r_W]; exact hW3_col2 A hA i
      · refine ⟨fun i => (-β)⁻¹ * A i 0, fun i j => ?_⟩
        have hnb : -β ≠ 0 := neg_ne_zero.mpr hβ
        fin_cases j
        · simp [r_W]; field_simp [hnb]
        · simp [r_W]; have h1 := hdep A hA i; field_simp [hnb]; linear_combination h1
        · simp [r_W]; exact hW3_col2 A hA i
    rcases hA_fac with ⟨v, hv⟩
    refine ⟨v, fun i j => ?_⟩
    have hBQ : B = A * Q⁻¹ := by simp [A, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ_unit]
    rw [hBQ, Matrix.mul_apply]
    simp only [hv, r, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  -- Step 2: Pick a 3D subspace `V₃ ≤ V` with NO common left kernel (greedy 3 columns spanning `ℂ³`)!
  have hex_V3 : ∃ V₃ : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ),
      V₃ ≤ V ∧ Module.finrank ℂ V₃ = 3 ∧ ∀ u : Fin 3 → ℂ, (∀ B ∈ V₃, Bᵀ *ᵥ u = 0) → u = 0 := by
    have hspan_cols : Submodule.span ℂ {c : Qudit 3 | ∃ B ∈ V, ∃ j : Fin 3, c = fun i => B i j} = ⊤ := by
      by_contra hne
      have hlt : Module.finrank ℂ (Submodule.span ℂ {c : Qudit 3 | ∃ B ∈ V, ∃ j : Fin 3, c = fun i => B i j}) < 3 := by
        have h1 := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
        rw [finrank_top] at h1; simpa [Qudit] using h1
      -- Pick a nonzero `u` orthogonal to all columns of all `B ∈ V`!
      let Scols := Submodule.span ℂ {c : Qudit 3 | ∃ B ∈ V, ∃ j : Fin 3, c = fun i => B i j}
      let bSc := Module.finBasis ℂ Scols
      let evalSc : Qudit 3 →ₗ[ℂ] (Fin (Module.finrank ℂ Scols) → ℂ) :=
        { toFun := fun u k => (bSc k).val ⬝ᵥ u
          map_add' := fun _ _ => by ext k; simp [dotProduct_add]
          map_smul' := fun _ _ => by ext k; simp [dotProduct_smul] }
      have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker evalSc) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker evalSc
        have hle : Module.finrank ℂ (LinearMap.range evalSc) ≤ Module.finrank ℂ Scols :=
          (Submodule.finrank_le _).trans (by simp)
        have h3 : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
        change Module.finrank ℂ Scols < 3 at hlt
        omega
      have hker_ne : LinearMap.ker evalSc ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hker_pos; omega
      obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      apply hu_ne; apply hno_left u; intro B hB; ext j
      have hmem : (fun i => B i j) ∈ Scols := Submodule.subset_span ⟨B, hB, j, rfl⟩
      have hrep := (bSc.sum_repr ⟨_, hmem⟩).symm
      have hcoe : (fun i => B i j) = ∑ k, bSc.repr ⟨_, hmem⟩ k • (bSc k).val :=
        (congr_arg Subtype.val hrep).trans (by simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower])
      change (fun i => B i j) ⬝ᵥ u = 0
      rw [hcoe, sum_dotProduct]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk : (bSc k).val ⬝ᵥ u = 0 := congr_fun hu_ker k
      rw [smul_dotProduct, smul_eq_mul, hk, mul_zero]
    -- Greedy pick 3 generators `(B₀, j₀), (B₁, j₁), (B₂, j₂)` whose columns are a basis of `ℂ³`!
    have hex0 : ∃ B₀ ∈ V, ∃ j₀ : Fin 3, (fun i => B₀ i j₀) ≠ 0 := by
      by_contra hall; push Not at hall
      have hbot : Submodule.span ℂ {c : Qudit 3 | ∃ B ∈ V, ∃ j : Fin 3, c = fun i => B i j} = ⊥ := by
        rw [eq_bot_iff, Submodule.span_le]; rintro _ ⟨B, hB, j, rfl⟩; exact hall B hB j
      rw [hbot] at hspan_cols; exact bot_ne_top hspan_cols
    rcases hex0 with ⟨B₀, hB₀, j₀, hc₀⟩
    have hex1 : ∃ B₁ ∈ V, ∃ j₁ : Fin 3, (fun i => B₁ i j₁) ∉ Submodule.span ℂ ({fun i => B₀ i j₀} : Set (Qudit 3)) := by
      by_contra hall; push Not at hall
      have hle : (⊤ : Submodule ℂ (Qudit 3)) ≤ Submodule.span ℂ ({fun i => B₀ i j₀} : Set _) := by
        rw [← hspan_cols, Submodule.span_le]; rintro _ ⟨B, hB, j, rfl⟩; exact hall B hB j
      have hfin := (Submodule.finrank_mono hle).trans (finrank_span_singleton hc₀).le
      rw [finrank_top] at hfin; simp [Qudit] at hfin
    rcases hex1 with ⟨B₁, hB₁, j₁, hc₁⟩
    have hex2 : ∃ B₂ ∈ V, ∃ j₂ : Fin 3,
        (fun i => B₂ i j₂) ∉ Submodule.span ℂ ({fun i => B₀ i j₀, fun i => B₁ i j₁} : Set (Qudit 3)) := by
      by_contra hall; push Not at hall
      have hle : (⊤ : Submodule ℂ (Qudit 3)) ≤ Submodule.span ℂ ({fun i => B₀ i j₀, fun i => B₁ i j₁} : Set _) := by
        rw [← hspan_cols, Submodule.span_le]; rintro _ ⟨B, hB, j, rfl⟩; exact hall B hB j
      have hfin : Module.finrank ℂ (⊤ : Submodule ℂ (Qudit 3)) ≤ 2 :=
        calc Module.finrank ℂ (⊤ : Submodule ℂ (Qudit 3))
            ≤ Module.finrank ℂ (Submodule.span ℂ ({fun i => B₀ i j₀, fun i => B₁ i j₁} : Set (Qudit 3))) :=
              Submodule.finrank_mono hle
          _ ≤ ({fun i => B₀ i j₀, fun i => B₁ i j₁} : Finset (Qudit 3)).card := by
              simpa using finrank_span_le_card ({fun i => B₀ i j₀, fun i => B₁ i j₁} : Set (Qudit 3))
          _ ≤ 2 := Finset.card_le_two
      rw [finrank_top] at hfin; simp [Qudit] at hfin
    rcases hex2 with ⟨B₂, hB₂, j₂, hc₂⟩
    let V0 : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) := Submodule.span ℂ ({B₀, B₁, B₂} : Set _)
    have hV0_le : V0 ≤ V := Submodule.span_le.mpr (by rintro _ (rfl | rfl | rfl) <;> assumption)
    have hV0_le3 : Module.finrank ℂ V0 ≤ 3 := by
      calc Module.finrank ℂ V0 ≤ ({B₀, B₁, B₂} : Finset _).card := by simpa [V0] using finrank_span_le_card ({B₀, B₁, B₂} : Set _)
        _ ≤ 3 := by exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
    have hV0_no_left : ∀ u : Fin 3 → ℂ, (∀ B ∈ V0, Bᵀ *ᵥ u = 0) → u = 0 := by
      intro u hu
      let c0 : Qudit 3 := fun i => B₀ i j₀
      let c1 : Qudit 3 := fun i => B₁ i j₁
      let c2 : Qudit 3 := fun i => B₂ i j₂
      have htop : Submodule.span ℂ ({c0, c1, c2} : Set (Qudit 3)) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have h1 : Module.finrank ℂ (Submodule.span ℂ ({c0} : Set (Qudit 3))) = 1 := finrank_span_singleton hc₀
        have h2 : Module.finrank ℂ (Submodule.span ℂ ({c0} : Set (Qudit 3))) <
            Module.finrank ℂ (Submodule.span ℂ ({c0, c1} : Set (Qudit 3))) := by
          apply Submodule.finrank_lt_finrank_of_lt
          refine lt_of_le_of_ne (Submodule.span_mono (by simp)) fun e => hc₁ ?_
          change c1 ∈ Submodule.span ℂ ({c0} : Set (Qudit 3))
          rw [e]; exact Submodule.subset_span (by simp)
        have h3 : Module.finrank ℂ (Submodule.span ℂ ({c0, c1} : Set (Qudit 3))) <
            Module.finrank ℂ (Submodule.span ℂ ({c0, c1, c2} : Set (Qudit 3))) := by
          apply Submodule.finrank_lt_finrank_of_lt
          refine lt_of_le_of_ne (Submodule.span_mono (by intro x hx; rcases hx with rfl | rfl <;> simp)) fun e => hc₂ ?_
          change c2 ∈ Submodule.span ℂ ({c0, c1} : Set (Qudit 3))
          rw [e]; exact Submodule.subset_span (by simp)
        have hle3 : Module.finrank ℂ (Submodule.span ℂ ({c0, c1, c2} : Set (Qudit 3))) ≤ 3 :=
          (Submodule.finrank_le _).trans (by simp [Qudit])
        have h3' : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
        omega
      have horth : ∀ x : Qudit 3, x ⬝ᵥ u = 0 := by
        intro x
        have hx : x ∈ Submodule.span ℂ ({c0, c1, c2} : Set (Qudit 3)) := by rw [htop]; trivial
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ (rfl | rfl | rfl)
          · exact congr_fun (hu B₀ (Submodule.subset_span (by simp))) j₀
          · exact congr_fun (hu B₁ (Submodule.subset_span (by simp))) j₁
          · exact congr_fun (hu B₂ (Submodule.subset_span (by simp))) j₂
        · simp
        · intro _ _ _ _ h1 h2; rw [add_dotProduct, h1, h2, add_zero]
        · intro _ _ _ h1; rw [smul_dotProduct, h1, smul_zero]
      ext i; simpa [dotProduct, Pi.single_apply] using horth (Pi.single i 1)
    -- Extend `V0` to a 3D subspace `V₃ ≤ V`!
    let V0_in_V : Submodule ℂ V := V0.comap V.subtype
    have hV0_in_dim : Module.finrank ℂ V0_in_V = Module.finrank ℂ V0 := by
      have hmap : V0_in_V.map V.subtype = V0 := by rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hV0_le]
      rw [← hmap]; exact (Submodule.equivMapOfInjective V.subtype Subtype.val_injective V0_in_V).finrank_eq
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl V0_in_V
    have hdimC : Module.finrank ℂ V0_in_V + Module.finrank ℂ C = Module.finrank ℂ V :=
      Submodule.finrank_add_eq_of_isCompl hC
    let k := 3 - Module.finrank ℂ V0
    have hk_le : k ≤ Module.finrank ℂ C := by omega
    let C' : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) := C.map V.subtype
    have hC'_dim : Module.finrank ℂ C' = Module.finrank ℂ C :=
      (Submodule.equivMapOfInjective V.subtype Subtype.val_injective C).finrank_eq.symm
    let bC : Module.Basis (Fin (Module.finrank ℂ C')) ℂ C :=
      (Module.finBasis ℂ C').map (Submodule.equivMapOfInjective V.subtype Subtype.val_injective C).symm
    let T : Submodule ℂ V := Submodule.span ℂ (Set.range fun j : Fin k => (bC ⟨j.val, by omega⟩ : V))
    have hT_le : T ≤ C := Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (bC ⟨j.val, by omega⟩).2)
    have hT_dim : Module.finrank ℂ T = k := by
      have hli : LinearIndependent ℂ (fun j : Fin k => (bC ⟨j.val, by omega⟩ : V)) := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        have hgC : ∑ j : Fin k, g j • bC ⟨j.val, by omega⟩ = 0 := Subtype.ext (by
          simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hg)
        have hrep := congr_arg bC.repr hgC
        rw [map_sum, map_zero] at hrep
        intro j
        have hj := congr_arg (fun f => f ⟨j.val, by omega⟩) hrep
        simp only [FunLike.coe_zero, Pi.zero_apply] at hj
        have hsum : (∑ i : Fin k, bC.repr (g i • bC ⟨i.val, by omega⟩)) ⟨j.val, by omega⟩ = g j := by
          have hlin' : (∑ i : Fin k, bC.repr (g i • bC ⟨i.val, by omega⟩)) ⟨j.val, by omega⟩ =
              ∑ i : Fin k, (bC.repr (g i • bC ⟨i.val, by omega⟩)) ⟨j.val, by omega⟩ := by
            simp
          rw [hlin', Finset.sum_eq_single j]
          · simp [map_smul, Module.Basis.repr_self]
          · intro i _ hij
            have hne : (⟨i.val, by omega⟩ : Fin (Module.finrank ℂ C')) ≠ ⟨j.val, by omega⟩ :=
              fun e => hij (Fin.ext (by simpa using congr_arg Fin.val e))
            simp [map_smul, Module.Basis.repr_self, hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hsum] at hj; exact hj
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    let V₃_in : Submodule ℂ V := V0_in_V ⊔ T
    have hV₃_in_dim : Module.finrank ℂ V₃_in = 3 := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq V0_in_V T
      have hinf : V0_in_V ⊓ T = ⊥ := by rw [eq_bot_iff]; exact (inf_le_inf_left V0_in_V hT_le).trans hC.disjoint.le_bot
      rw [hinf, finrank_bot, add_zero, hV0_in_dim, hT_dim] at hsum
      change Module.finrank ℂ V₃_in = Module.finrank ℂ V0 + (3 - Module.finrank ℂ V0) at hsum
      omega
    let V₃ : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) := V₃_in.map V.subtype
    refine ⟨V₃, by rintro _ ⟨B, _, rfl⟩; exact B.2,
      (Submodule.equivMapOfInjective V.subtype Subtype.val_injective V₃_in).finrank_eq.symm.trans hV₃_in_dim,
      fun u hu => hV0_no_left u fun B hB => hu B ⟨⟨B, hV0_le hB⟩, Submodule.mem_sup_left hB, rfl⟩⟩
  rcases hex_V3 with ⟨V₃, hV₃_le, hdimV₃, hV₃_no_left⟩
  -- Step 3: Split on whether `V₃` has a common right kernel!
  by_cases hV₃_rk : ∃ r₁ : Fin 3 → ℂ, r₁ ≠ 0 ∧ ∀ B ∈ V₃, B *ᵥ r₁ = 0
  · obtain ⟨r, hr_ne, hr_V₃⟩ := hcommon_right_ker V₃ hV₃_le hdimV₃ hV₃_rk
    -- Extend from `V₃` to ALL of `V`! (If `∃ B ∈ V` not of the form `v ⊗ rᵀ`, then `so₃ * V₃` has dim 3 + `so₃ * B` adds dim ≥ 2 → 5 > 4!)
    refine ⟨r, hr_ne, fun B hB => ?_⟩
    by_contra hnot
    -- First show `V₃ = { v ⊗ rᵀ : v ∈ ℂ³ }` (since both have dim 3)!
    let tenR : Qudit 3 →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
      { toFun := fun v => Matrix.of fun i j => v i * r j
        map_add' := fun _ _ => by ext i j; simp [add_mul]
        map_smul' := fun _ _ => by ext i j; simp [mul_assoc] }
    have htenR_inj : Function.Injective tenR := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have hex_j : ∃ j₀ : Fin 3, r j₀ ≠ 0 := by by_contra hall; push Not at hall; exact hr_ne (funext hall)
      rcases hex_j with ⟨j₀, hj₀⟩
      ext i; exact (mul_eq_zero.mp (congr_fun (congr_fun hv i) j₀)).resolve_right hj₀
    have hV₃_eq : V₃ = LinearMap.range tenR := by
      apply Submodule.eq_of_le_of_finrank_eq
      · intro B' hB'; obtain ⟨v, hv⟩ := hr_V₃ B' hB'; exact ⟨v, by ext i j; exact (hv i j).symm⟩
      · rw [hdimV₃, LinearMap.finrank_range_of_inj htenR_inj]; simp [Qudit]
    -- `LinearMap.range tenR ≤ S_prod` (since `so₃ * ℂ³ = ℂ³`, every `v ⊗ rᵀ = (skewMat3_c x *ᵥ y) ⊗ rᵀ ∈ S_prod`)!
    have hR_le_S : LinearMap.range tenR ≤ S_prod := by
      rintro _ ⟨v, rfl⟩
      have hgen_cross : ∀ x y : Qudit 3, tenR (cross3_c x y) ∈ S_prod := fun x y => by
        have hmem : tenR y ∈ V₃ := hV₃_eq.symm ▸ ⟨y, rfl⟩
        have heq : tenR (cross3_c x y) = skewMat3_c x * tenR y := by
          ext i j; have h1 := congr_fun (skewMat3_c_mulVec x y) i
          simp only [tenR, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.mul_apply,
            Matrix.mulVec, dotProduct] at h1 ⊢
          rw [← h1, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [heq]; exact Submodule.subset_span ⟨x, tenR y, hV₃_le hmem, rfl⟩
      have he0 : tenR (Pi.single 0 1) ∈ S_prod := by
        convert hgen_cross ![0, 1, 0] ![0, 0, 1] using 1; congr 1; ext i; fin_cases i <;> simp [cross3_c]
      have he1 : tenR (Pi.single 1 1) ∈ S_prod := by
        convert hgen_cross ![0, 0, 1] ![1, 0, 0] using 1; congr 1; ext i; fin_cases i <;> simp [cross3_c]
      have he2 : tenR (Pi.single 2 1) ∈ S_prod := by
        convert hgen_cross ![1, 0, 0] ![0, 1, 0] using 1; congr 1; ext i; fin_cases i <;> simp [cross3_c]
      have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
        ext i; fin_cases i <;> simp
      rw [hv, map_add, map_add, map_smul, map_smul, map_smul]
      exact S_prod.add_mem (S_prod.add_mem (S_prod.smul_mem _ he0) (S_prod.smul_mem _ he1)) (S_prod.smul_mem _ he2)
    -- Since `B ∉ range tenR`, pick `s : Qudit 3` orthogonal to `r` (`r ⬝ᵥ s = 0`) with `w := B *ᵥ s ≠ 0`!
    have hex_s : ∃ s : Qudit 3, r ⬝ᵥ s = 0 ∧ B *ᵥ s ≠ 0 := by
      by_contra hall; push Not at hall
      apply hnot
      -- If `∀ s, r ⬝ᵥ s = 0 → B *ᵥ s = 0`, then every row of `B` lies in `span {r}`, so `B = v ⊗ rᵀ`!
      have hex_j : ∃ j₀ : Fin 3, r j₀ ≠ 0 := by by_contra h0; push Not at h0; exact hr_ne (funext h0)
      rcases hex_j with ⟨j₀, hj₀⟩
      refine ⟨fun i => (r j₀)⁻¹ * B i j₀, fun i j => ?_⟩
      let s : Qudit 3 := r j₀ • Pi.single j 1 - r j • Pi.single j₀ 1
      have hrs : r ⬝ᵥ s = 0 := by
        fin_cases j <;> fin_cases j₀ <;> simp [s, dotProduct, Fin.sum_univ_three] <;> ring
      have hBs := congr_fun (hall s hrs) i
      have hsum : B i j * r j₀ - B i j₀ * r j = 0 := by
        fin_cases j <;> fin_cases j₀ <;>
          simp [s, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hBs ⊢ <;>
          linear_combination hBs
      field_simp [hj₀]; linear_combination hsum
    rcases hex_s with ⟨s, hrs, hBs_ne⟩
    -- Map `M ↦ M *ᵥ s` kills `range tenR` (since `(v ⊗ rᵀ) *ᵥ s = (r ⬝ᵥ s) • v = 0`),
    -- and maps `S_prod` onto `so₃ * (B *ᵥ s)` (dim 2!), so `dim S_prod ≥ 3 + 2 = 5 > 4`!
    let evalS : S_prod →ₗ[ℂ] Qudit 3 :=
      { toFun := fun M => M.val *ᵥ s
        map_add' := fun _ _ => Matrix.add_mulVec _ _ _
        map_smul' := fun _ _ => Matrix.smul_mulVec _ _ _ }
    have hker_ge3 : 3 ≤ Module.finrank ℂ (LinearMap.ker evalS) := by
      let subK : Submodule ℂ S_prod := (LinearMap.range tenR).comap S_prod.subtype
      have hsub_le : subK ≤ LinearMap.ker evalS := by
        rintro M ⟨v, hv⟩; rw [LinearMap.mem_ker]
        have hv' : M.val = tenR v := hv.symm
        change M.val *ᵥ s = 0; rw [hv']
        ext i; simp only [tenR, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.mulVec, dotProduct]
        have hfac : ∑ j : Fin 3, v i * r j * s j = v i * (r ⬝ᵥ s) := by
          simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hfac, hrs, mul_zero]; rfl
      have hmap : subK.map S_prod.subtype = LinearMap.range tenR := by
        rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hR_le_S]
      have hdim_sub : Module.finrank ℂ subK = 3 := by
        have h1 := (Submodule.equivMapOfInjective S_prod.subtype Subtype.val_injective subK).finrank_eq
        rw [hmap, LinearMap.finrank_range_of_inj htenR_inj] at h1; simpa [Qudit] using h1
      have hmono := Submodule.finrank_mono hsub_le; omega
    have hrng_ge2 : 2 ≤ Module.finrank ℂ (LinearMap.range evalS) := by
      have hle : Submodule.span ℂ {u : Qudit 3 | ∃ x : Qudit 3, u = skewMat3_c x *ᵥ (B *ᵥ s)} ≤ LinearMap.range evalS := by
        rw [Submodule.span_le]; rintro _ ⟨x, rfl⟩
        exact ⟨⟨skewMat3_c x * B, Submodule.subset_span ⟨x, B, hB, rfl⟩⟩, by simp [evalS, Matrix.mulVec_mulVec]⟩
      rw [← finrank_so3_mulVec (B *ᵥ s) hBs_ne]; exact Submodule.finrank_mono hle
    have hrn := LinearMap.finrank_range_add_finrank_ker evalS
    change Module.finrank ℂ S_prod ≤ 4 at hdim_so3V
    omega
  · -- `V₃` has NO common right kernel AND NO common left kernel! Apply `singular_mat3_space_classification`!
    exfalso
    push Not at hV₃_rk
    let bV₃ : Module.Basis (Fin 3) ℂ V₃ := Module.finBasisOfFinrankEq ℂ V₃ hdimV₃
    let M3 : Qudit 3 →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
      { toFun := fun z => ∑ j : Fin 3, z j • (bV₃ j).val
        map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun α _ => by simp [Finset.smul_sum, smul_smul] }
    have hM3_mem : ∀ z : Qudit 3, M3 z ∈ V₃ := fun z => by
      change (∑ j : Fin 3, z j • (bV₃ j).val) ∈ V₃
      exact Submodule.sum_mem _ fun j _ => V₃.smul_mem _ (bV₃ j).2
    have hM3_surj : ∀ B ∈ V₃, ∃ z : Qudit 3, M3 z = B := fun B hB =>
      ⟨fun j => bV₃.repr ⟨B, hB⟩ j, by
        have hrep := bV₃.sum_repr ⟨B, hB⟩
        exact (congr_arg Subtype.val hrep).trans rfl⟩
    have hM3_det : ∀ z : Qudit 3, (M3 z).det = 0 := fun z => hsing (M3 z) (hV₃_le (hM3_mem z))
    have hM3_no_right : ∀ v : Qudit 3, (∀ z : Qudit 3, M3 z *ᵥ v = 0) → v = 0 := fun v hv => by
      by_contra hv_ne
      obtain ⟨B, hB, hBv⟩ := hV₃_rk v hv_ne
      obtain ⟨z, rfl⟩ := hM3_surj B hB; exact hBv (hv z)
    have hM3_no_left : ∀ u : Qudit 3, (∀ z : Qudit 3, (M3 z)ᵀ *ᵥ u = 0) → u = 0 := fun u hu =>
      hV₃_no_left u fun B hB => by obtain ⟨z, rfl⟩ := hM3_surj B hB; exact hu z
    rcases singular_mat3_space_classification M3 hM3_det hM3_no_right hM3_no_left with
        ⟨U, hdimU, w, hcomp⟩ | ⟨P, Q, hP, hQ, hskew⟩
    · -- **Subcase (C): `(2, 1)`-compression space** → `dim S_prod ≥ 2 + 2 + 2 = 6 > 4`!
      have hw_ne : w ≠ 0 := by
        intro hw0; subst hw0
        have hU_ne : U ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hdimU; omega
        obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne
        exact hu_ne (hM3_no_right u fun z => by simpa using hcomp z u hu_mem)
      let bU : Module.Basis (Fin 2) ℂ U := Module.finBasisOfFinrankEq ℂ U hdimU
      obtain ⟨Uc, hUc⟩ := Submodule.exists_isCompl U
      have hdimUc : Module.finrank ℂ Uc = 1 := by
        have hsum := Submodule.finrank_add_eq_of_isCompl hUc
        have h3 : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
        omega
      let bUc : Module.Basis (Fin 1) ℂ Uc := Module.finBasisOfFinrankEq ℂ Uc hdimUc
      let u0 : Qudit 3 := (bU 0).val; let u1 : Qudit 3 := (bU 1).val; let u2 : Qudit 3 := (bUc 0).val
      -- Map `evalU01 : V₃ →ₗ (Fin 2 → ℂ)` extracting `(a(B), b(B))` where `B *ᵥ u0 = a(B) • w, B *ᵥ u1 = b(B) • w`!
      have hcoeff : ∀ (i : Fin 2) (B : V₃), ∃ α : ℂ, B.val *ᵥ (bU i).val = α • w := fun i B => by
        obtain ⟨z, hz⟩ := hM3_surj B.val B.2
        have hm := hcomp z (bU i).val (bU i).2; rw [hz, Submodule.mem_span_singleton] at hm
        rcases hm with ⟨α, hα⟩; exact ⟨α, hα.symm⟩
      choose cf hcf using hcoeff
      let evalAB : V₃ →ₗ[ℂ] (Fin 2 → ℂ) :=
        { toFun := fun B i => cf i B
          map_add' := fun B₁ B₂ => by
            ext i; have h1 := hcf i (B₁ + B₂); have h2 := hcf i B₁; have h3 := hcf i B₂
            have hsum : (cf i (B₁ + B₂) - (cf i B₁ + cf i B₂)) • w = 0 := by
              rw [sub_smul, add_smul, ← h1, ← h2, ← h3, Submodule.coe_add, Matrix.add_mulVec, sub_self]
            exact sub_eq_zero.mp ((smul_eq_zero.mp hsum).resolve_right hw_ne)
          map_smul' := fun α B => by
            ext i; have h1 := hcf i (α • B); have h2 := hcf i B
            have hsum : (cf i (α • B) - α * cf i B) • w = 0 := by
              rw [sub_smul, mul_smul, ← h1, ← h2, Submodule.coe_smul_of_tower, Matrix.smul_mulVec, sub_self]
            exact sub_eq_zero.mp ((smul_eq_zero.mp hsum).resolve_right hw_ne) }
      -- `evalAB` is surjective (else some nonzero `α • u0 + β • u1` is in common right kernel of `V₃`!)
      have hevalAB_surj : Function.Surjective evalAB := by
        rw [← LinearMap.range_eq_top]; by_contra hne
        have hlt : Module.finrank ℂ (LinearMap.range evalAB) < 2 := by
          have h1 := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
          rw [finrank_top] at h1; simpa using h1
        let rng := LinearMap.range evalAB
        let bR := Module.finBasis ℂ rng
        let ev : (Fin 2 → ℂ) →ₗ[ℂ] (Fin (Module.finrank ℂ rng) → ℂ) :=
          { toFun := fun g k => g ⬝ᵥ (bR k).val, map_add' := fun _ _ => by ext k; simp [add_dotProduct],
            map_smul' := fun _ _ => by ext k; simp [smul_dotProduct] }
        have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker ev) := by
          have hrn := LinearMap.finrank_range_add_finrank_ker ev
          have hle : Module.finrank ℂ (LinearMap.range ev) ≤ Module.finrank ℂ rng := (Submodule.finrank_le _).trans (by simp)
          have h2 : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by simp
          change Module.finrank ℂ rng < 2 at hlt
          omega
        have hker_ne : LinearMap.ker ev ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hker_pos; omega
        obtain ⟨g, hg_ker, hg_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
        have hgv0 : g 0 • u0 + g 1 • u1 = 0 := hM3_no_right _ fun z => by
          let Bz : V₃ := ⟨M3 z, hM3_mem z⟩
          have hdot : g ⬝ᵥ evalAB Bz = 0 := by
            have hrep := (bR.sum_repr ⟨evalAB Bz, ⟨Bz, rfl⟩⟩).symm
            have hcoe : evalAB Bz = ∑ k, bR.repr ⟨evalAB Bz, ⟨Bz, rfl⟩⟩ k • (bR k).val := by
              have h1 := congr_arg Subtype.val hrep; rw [Submodule.coe_sum] at h1; exact h1
            rw [hcoe, dotProduct_sum]
            refine Finset.sum_eq_zero fun k _ => ?_
            have hgk : g ⬝ᵥ (bR k).val = 0 := congr_fun hg_ker k
            rw [dotProduct_smul, smul_eq_mul, hgk, mul_zero]
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
          change g 0 • (Bz.val *ᵥ (bU 0).val) + g 1 • (Bz.val *ᵥ (bU 1).val) = 0
          rw [hcf 0 Bz, hcf 1 Bz, smul_smul, smul_smul, ← add_smul]
          have heq : g 0 * cf 0 Bz + g 1 * cf 1 Bz = 0 := by simpa [dotProduct, Fin.sum_univ_two, evalAB] using hdot
          rw [heq, zero_smul]
        exact hg_ne (funext (Fintype.linearIndependent_iff.mp bU.linearIndependent g (by rw [Fin.sum_univ_two]; exact Subtype.ext hgv0)))
      -- Pick `B1, B2 ∈ V₃` with `evalAB B1 = e₀, evalAB B2 = e₁`, and nonzero `B3 ∈ ker evalAB`!
      obtain ⟨B1, hB1⟩ := hevalAB_surj ![1, 0]
      obtain ⟨B2, hB2⟩ := hevalAB_surj ![0, 1]
      have hkerAB_pos : 0 < Module.finrank ℂ (LinearMap.ker evalAB) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker evalAB
        rw [LinearMap.range_eq_top.mpr hevalAB_surj, finrank_top, hdimV₃] at hrn
        have h2 : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by simp
        omega
      have hkerAB_ne : LinearMap.ker evalAB ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hkerAB_pos; omega
      obtain ⟨B3, hB3_ker, hB3_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerAB_ne
      let v3 : Qudit 3 := B3.val *ᵥ u2
      have hv3_ne : v3 ≠ 0 := by
        intro hv3_0; apply hB3_ne; apply Subtype.ext; ext i j
        -- Since `B3` kills `u0, u1, u2` (a basis of `ℂ³`), `B3 = 0`!
        have htop : U ⊔ Uc = ⊤ := hUc.sup_eq_top
        have hB3_all : ∀ x : Qudit 3, B3.val *ᵥ x = 0 := fun x => by
          have hx : x ∈ U ⊔ Uc := by rw [htop]; trivial
          rcases Submodule.mem_sup.mp hx with ⟨xU, hxU, xC, hxC, rfl⟩
          have hrU := (bU.sum_repr ⟨xU, hxU⟩).symm; rw [Fin.sum_univ_two] at hrU
          have hrC := (bUc.sum_repr ⟨xC, hxC⟩).symm; rw [Fin.sum_univ_one] at hrC
          have hxU_eq : xU = bU.repr ⟨xU, hxU⟩ 0 • (bU 0).val + bU.repr ⟨xU, hxU⟩ 1 • (bU 1).val := by
            simpa using congr_arg Subtype.val hrU
          have hxC_eq : xC = bUc.repr ⟨xC, hxC⟩ 0 • u2 := by simpa [u2] using congr_arg Subtype.val hrC
          have hc0 : cf 0 B3 = 0 := congr_fun hB3_ker 0
          have hc1 : cf 1 B3 = 0 := congr_fun hB3_ker 1
          have h0 : B3.val *ᵥ (bU 0).val = 0 := by rw [hcf 0 B3, hc0, zero_smul]
          have h1 : B3.val *ᵥ (bU 1).val = 0 := by rw [hcf 1 B3, hc1, zero_smul]
          rw [hxU_eq, hxC_eq, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
            Matrix.mulVec_smul, h0, h1, show B3.val *ᵥ u2 = 0 from hv3_0]; simp
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congr_fun (hB3_all (Pi.single j 1)) i
      -- Map `ev01 : S_prod →ₗ Qudit 3 × Qudit 3` sending `M ↦ (M *ᵥ u0, M *ᵥ u1)`:
      -- `dim(range ev01) ≥ 4` (`(so₃*w, 0)` + `(0, so₃*w)`) AND `dim(ker ev01) ≥ 2` (`so₃ * B3` maps `u2 ↦ so₃ * v3`) → `dim S_prod ≥ 6 > 4`!
      let ev01 : S_prod →ₗ[ℂ] Qudit 3 × Qudit 3 :=
        { toFun := fun M => (M.val *ᵥ u0, M.val *ᵥ u1)
          map_add' := fun _ _ => by simp [Matrix.add_mulVec]
          map_smul' := fun _ _ => by simp [Matrix.smul_mulVec] }
      let Uw := Submodule.span ℂ {y : Qudit 3 | ∃ x : Qudit 3, y = skewMat3_c x *ᵥ w}
      have hUw_dim : Module.finrank ℂ Uw = 2 := finrank_so3_mulVec w hw_ne
      have hrng_ge4 : 4 ≤ Module.finrank ℂ (LinearMap.range ev01) := by
        let prodU : Submodule ℂ (Qudit 3 × Qudit 3) :=
          Uw.map (LinearMap.inl ℂ (Qudit 3) (Qudit 3)) ⊔ Uw.map (LinearMap.inr ℂ (Qudit 3) (Qudit 3))
        have hle : prodU ≤ LinearMap.range ev01 := by
          have hB1_0 : cf 0 B1 = 1 := congr_fun hB1 0
          have hB1_1 : cf 1 B1 = 0 := congr_fun hB1 1
          have hB2_0 : cf 0 B2 = 0 := congr_fun hB2 0
          have hB2_1 : cf 1 B2 = 1 := congr_fun hB2 1
          refine sup_le ?_ ?_
          · rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
            refine ⟨⟨skewMat3_c x * B1.val, Submodule.subset_span ⟨x, B1.val, hV₃_le B1.2, rfl⟩⟩, ?_⟩
            apply Prod.ext
            · change (skewMat3_c x * B1.val) *ᵥ (bU 0).val = skewMat3_c x *ᵥ w
              rw [← Matrix.mulVec_mulVec, hcf 0 B1, hB1_0, one_smul]
            · change (skewMat3_c x * B1.val) *ᵥ (bU 1).val = 0
              rw [← Matrix.mulVec_mulVec, hcf 1 B1, hB1_1, zero_smul, Matrix.mulVec_zero]
          · rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
            refine ⟨⟨skewMat3_c x * B2.val, Submodule.subset_span ⟨x, B2.val, hV₃_le B2.2, rfl⟩⟩, ?_⟩
            apply Prod.ext
            · change (skewMat3_c x * B2.val) *ᵥ (bU 0).val = 0
              rw [← Matrix.mulVec_mulVec, hcf 0 B2, hB2_0, zero_smul, Matrix.mulVec_zero]
            · change (skewMat3_c x * B2.val) *ᵥ (bU 1).val = skewMat3_c x *ᵥ w
              rw [← Matrix.mulVec_mulVec, hcf 1 B2, hB2_1, one_smul]
        have hdisj : Uw.map (LinearMap.inl ℂ (Qudit 3) (Qudit 3)) ⊓ Uw.map (LinearMap.inr ℂ (Qudit 3) (Qudit 3)) = ⊥ := by
          rw [eq_bot_iff]; rintro ⟨a, b⟩ ⟨⟨x, _, h1⟩, ⟨y, _, h2⟩⟩
          simp only [LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk.injEq] at h1 h2
          rw [Submodule.mem_bot]; exact Prod.ext h2.1.symm h1.2.symm
        have hdimP : Module.finrank ℂ prodU = 4 := by
          have hsum := Submodule.finrank_sup_add_finrank_inf_eq
            (Uw.map (LinearMap.inl ℂ (Qudit 3) (Qudit 3))) (Uw.map (LinearMap.inr ℂ (Qudit 3) (Qudit 3)))
          have h1 := (Submodule.equivMapOfInjective (LinearMap.inl ℂ (Qudit 3) (Qudit 3))
            (fun _ _ e => congr_arg Prod.fst e) Uw).finrank_eq
          have h2 := (Submodule.equivMapOfInjective (LinearMap.inr ℂ (Qudit 3) (Qudit 3))
            (fun _ _ e => congr_arg Prod.snd e) Uw).finrank_eq
          rw [hdisj, finrank_bot, add_zero, ← h1, ← h2, hUw_dim] at hsum; exact hsum
        rw [← hdimP]; exact Submodule.finrank_mono hle
      have hker_ge2 : 2 ≤ Module.finrank ℂ (LinearMap.ker ev01) := by
        let ev2 : LinearMap.ker ev01 →ₗ[ℂ] Qudit 3 :=
          { toFun := fun M => M.val.val *ᵥ u2, map_add' := fun _ _ => Matrix.add_mulVec _ _ _,
            map_smul' := fun _ _ => Matrix.smul_mulVec _ _ _ }
        have hle : Submodule.span ℂ {y : Qudit 3 | ∃ x : Qudit 3, y = skewMat3_c x *ᵥ v3} ≤ LinearMap.range ev2 := by
          rw [Submodule.span_le]; rintro _ ⟨x, rfl⟩
          let M : S_prod := ⟨skewMat3_c x * B3.val, Submodule.subset_span ⟨x, B3.val, hV₃_le B3.2, rfl⟩⟩
          have hM_ker : M ∈ LinearMap.ker ev01 := by
            have hc0 : cf 0 B3 = 0 := congr_fun hB3_ker 0
            have hc1 : cf 1 B3 = 0 := congr_fun hB3_ker 1
            rw [LinearMap.mem_ker]; apply Prod.ext
            · change (skewMat3_c x * B3.val) *ᵥ (bU 0).val = 0
              rw [← Matrix.mulVec_mulVec, hcf 0 B3, hc0, zero_smul, Matrix.mulVec_zero]
            · change (skewMat3_c x * B3.val) *ᵥ (bU 1).val = 0
              rw [← Matrix.mulVec_mulVec, hcf 1 B3, hc1, zero_smul, Matrix.mulVec_zero]
          exact ⟨⟨M, hM_ker⟩, by simp [ev2, M, v3, Matrix.mulVec_mulVec]⟩
        rw [← finrank_so3_mulVec v3 hv3_ne]
        exact (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le ev2)
      have hrn := LinearMap.finrank_range_add_finrank_ker ev01
      change Module.finrank ℂ S_prod ≤ 4 at hdim_so3V
      omega
    · -- **Subcase (B): `V₃ = P⁻¹ · so₃ · Q⁻¹`** → `dim S_prod ≥ 3 + 3 = 6 > 4`!
      -- Since `M3` is injective (`bV₃` is a basis), `P * M3 z * Q` sweeps ALL of `so₃(ℂ)`!
      let φLin : Qudit 3 →ₗ[ℂ] Qudit 3 :=
        { toFun := fun z => ![(P * M3 z * Q) 2 1, (P * M3 z * Q) 0 2, (P * M3 z * Q) 1 0]
          map_add' := fun _ _ => by ext i; fin_cases i <;> simp [map_add, Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun _ _ => by ext i; fin_cases i <;> simp [map_smul] }
      have hφ_eq : ∀ z : Qudit 3, P * M3 z * Q = skewMat3_c (φLin z) := fun z => skewMat3_c_of_skew _ (hskew z)
      have hM3_inj : Function.Injective M3 := by
        rw [injective_iff_map_eq_zero]; intro z hz
        exact funext (Fintype.linearIndependent_iff.mp bV₃.linearIndependent z (Subtype.ext hz))
      have hφ_inj : Function.Injective φLin := by
        intro z₁ z₂ h1
        have h2 : P * M3 z₁ * Q = P * M3 z₂ * Q := by rw [hφ_eq, hφ_eq, h1]
        have h3 := congr_arg (fun A => P⁻¹ * A * Q⁻¹) h2
        simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ, Matrix.mul_one] at h3
        rw [← Matrix.mul_assoc P⁻¹ P, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul,
          ← Matrix.mul_assoc P⁻¹ P, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul] at h3
        exact hM3_inj h3
      have hφ_bij : Function.Bijective φLin := ⟨hφ_inj, by
        have hrn := LinearMap.finrank_range_add_finrank_ker φLin
        rw [LinearMap.ker_eq_bot.mpr hφ_inj, finrank_bot, add_zero] at hrn
        exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrn)⟩
      let φ : Qudit 3 ≃ₗ[ℂ] Qudit 3 := LinearEquiv.ofBijective φLin hφ_bij
      -- Every `P⁻¹ * skewMat3_c y * Q⁻¹` lies in `V₃`!
      have hmem_so3 : ∀ y : Qudit 3, P⁻¹ * skewMat3_c y * Q⁻¹ ∈ V₃ := fun y => by
        set z := φ.symm y
        have hφz : φLin z = y := φ.apply_symm_apply y
        have h1 : P * M3 z * Q = skewMat3_c y := (hφ_eq z).trans (congr_arg skewMat3_c hφz)
        have heq : M3 z = P⁻¹ * skewMat3_c y * Q⁻¹ := by
          calc M3 z = (P⁻¹ * P) * M3 z * (Q * Q⁻¹) := by
                rw [Matrix.nonsing_inv_mul _ hP, Matrix.mul_nonsing_inv _ hQ, Matrix.one_mul, Matrix.mul_one]
            _ = P⁻¹ * (P * M3 z * Q) * Q⁻¹ := by simp only [Matrix.mul_assoc]
            _ = P⁻¹ * skewMat3_c y * Q⁻¹ := by rw [h1]
        rw [← heq]; exact hM3_mem z
      -- Evaluate `S_prod` at `q0 := Q *ᵥ e₀`!
      -- (1) Kernel of `M ↦ M *ᵥ q0` contains `so₃ * (P⁻¹ * E_0 * Q⁻¹)` (dim 3, since `rank(P⁻¹ * E_0) = 2`!)
      -- (2) Image of `M ↦ M *ᵥ q0` contains `so₃ * (P⁻¹ * e₂)` (from `E_1`) + `so₃ * (P⁻¹ * e₁)` (from `E_2`) = `ℂ³` (dim 3!)
      -- Total `dim S_prod ≥ 3 + 3 = 6 > 4`!
      let q0 : Qudit 3 := Q *ᵥ Pi.single 0 1
      let evQ0 : S_prod →ₗ[ℂ] Qudit 3 :=
        { toFun := fun M => M.val *ᵥ q0, map_add' := fun _ _ => Matrix.add_mulVec _ _ _,
          map_smul' := fun _ _ => Matrix.smul_mulVec _ _ _ }
      have hrng_eq3 : Module.finrank ℂ (LinearMap.range evQ0) = 3 := by
        let w1 : Qudit 3 := P⁻¹ *ᵥ Pi.single 1 1
        let w2 : Qudit 3 := P⁻¹ *ᵥ Pi.single 2 1
        have hw12_li : LinearIndependent ℂ ![w1, w2] := by
          rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
          have h1 := congr_arg (P *ᵥ ·) hg
          rw [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at h1
          dsimp only [w1, w2] at h1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hP,
            Matrix.one_mulVec, Matrix.one_mulVec] at h1
          have e1 := congr_fun h1 1; have e2 := congr_fun h1 2; simp at e1 e2
          intro i; fin_cases i; exact e1; exact e2
        have hw1_ne : w1 ≠ 0 := fun h0 => by
          have h1 := congr_arg (P *ᵥ ·) h0
          rw [Matrix.mulVec_zero] at h1; dsimp only [w1] at h1
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hP, Matrix.one_mulVec] at h1
          exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h1 (1 : Fin 3))
        have hw2_ne : w2 ≠ 0 := fun h0 => by
          have h1 := congr_arg (P *ᵥ ·) h0
          rw [Matrix.mulVec_zero] at h1; dsimp only [w2] at h1
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hP, Matrix.one_mulVec] at h1
          exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h1 (2 : Fin 3))
        let U1 := Submodule.span ℂ {u : Qudit 3 | ∃ x : Qudit 3, u = skewMat3_c x *ᵥ w1}
        let U2 := Submodule.span ℂ {u : Qudit 3 | ∃ x : Qudit 3, u = skewMat3_c x *ᵥ w2}
        have hU1_le : U1 ≤ LinearMap.range evQ0 := by
          dsimp only [U1]; rw [Submodule.span_le]; rintro _ ⟨x, rfl⟩
          refine ⟨⟨skewMat3_c x * (P⁻¹ * skewMat3_c ![0, 0, 1] * Q⁻¹),
            Submodule.subset_span ⟨x, _, hV₃_le (hmem_so3 ![0, 0, 1]), rfl⟩⟩, ?_⟩
          simp only [evQ0, LinearMap.coe_mk, AddHom.coe_mk, q0, Matrix.mulVec_mulVec,
            Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQ, Matrix.mul_one]
          have hE2 : skewMat3_c ![0, 0, 1] *ᵥ Pi.single 0 (1 : ℂ) = Pi.single 1 1 := by
            ext i; fin_cases i <;> simp [skewMat3_c, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hE2]
        have hU2_le : U2 ≤ LinearMap.range evQ0 := by
          dsimp only [U2]; rw [Submodule.span_le]; rintro _ ⟨x, rfl⟩
          refine ⟨⟨skewMat3_c (-x) * (P⁻¹ * skewMat3_c ![0, 1, 0] * Q⁻¹),
            Submodule.subset_span ⟨-x, _, hV₃_le (hmem_so3 ![0, 1, 0]), rfl⟩⟩, ?_⟩
          simp only [evQ0, LinearMap.coe_mk, AddHom.coe_mk, q0, Matrix.mulVec_mulVec,
            Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQ, Matrix.mul_one]
          have hE1 : skewMat3_c ![0, 1, 0] *ᵥ Pi.single 0 (1 : ℂ) = -Pi.single 2 1 := by
            ext i; fin_cases i <;> simp [skewMat3_c, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hE1, Matrix.mulVec_neg, Matrix.mulVec_neg]
          have hneg : skewMat3_c (-x) = -skewMat3_c x := by
            have := skewMat3_c_smul (-1) x; simpa using this
          rw [hneg, Matrix.neg_mulVec, neg_neg]
        -- `U1 ≠ U2` (since `U1 = {w1}^⊥`, `U2 = {w2}^⊥`, and `w1, w2` are linearly independent), so `dim (U1 ⊔ U2) = 3`!
        have hU1_ne_U2 : U1 ≠ U2 := by
          intro heq
          have hdot1 : ∀ u ∈ U1, u ⬝ᵥ w1 = 0 := fun u hu => by
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
            · rintro _ ⟨x, rfl⟩; rw [skewMat3_c_mulVec]
              simp only [dotProduct, Fin.sum_univ_three, cross3_c, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
            · simp
            · intro _ _ _ _ h1 h2; rw [add_dotProduct, h1, h2, add_zero]
            · intro _ _ _ h1; rw [smul_dotProduct, h1, smul_zero]
          have hcr : cross3_c w1 w2 = 0 := by
            ext k
            have hm : skewMat3_c (Pi.single k 1) *ᵥ w2 ∈ U1 := heq ▸ Submodule.subset_span ⟨Pi.single k 1, rfl⟩
            have h1 := hdot1 _ hm; rw [skewMat3_c_mulVec] at h1
            fin_cases k <;> (simp [dotProduct, Fin.sum_univ_three, cross3_c] at h1 ⊢; linear_combination -h1)
          have h0 := congr_fun hcr 0; have h1 := congr_fun hcr 1; have h2 := congr_fun hcr 2
          simp only [cross3_c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply] at h0 h1 h2
          -- `w1 × w2 = 0` contradicts linear independence `hw12_li`!
          have hdep : ∃ α : ℂ, w1 = α • w2 := by
            by_cases h20 : w2 0 ≠ 0
            · refine ⟨w1 0 / w2 0, ?_⟩; ext i; fin_cases i
              · simp; field_simp [h20]
              · simp; field_simp [h20]; linear_combination -h2
              · simp; field_simp [h20]; linear_combination h1
            · push Not at h20
              by_cases h21 : w2 1 ≠ 0
              · refine ⟨w1 1 / w2 1, ?_⟩; ext i; fin_cases i
                · simp [h20]; rw [h20, mul_zero, sub_zero] at h2; exact (mul_eq_zero.mp h2).resolve_right h21
                · simp; field_simp [h21]
                · simp; field_simp [h21]; linear_combination -h0
              · push Not at h21
                have h22 : w2 2 ≠ 0 := fun h => hw2_ne (by ext i; fin_cases i; exact h20; exact h21; exact h)
                refine ⟨w1 2 / w2 2, ?_⟩; ext i; fin_cases i
                · simp [h20]; rw [h20, mul_zero, zero_sub, neg_eq_zero] at h1; exact (mul_eq_zero.mp h1).resolve_right h22
                · simp [h21]; rw [h21, mul_zero, sub_zero] at h0; exact (mul_eq_zero.mp h0).resolve_right h22
                · simp; field_simp [h22]
          rcases hdep with ⟨α, hα⟩
          have hz := Fintype.linearIndependent_iff.mp hw12_li ![1, -α] (by rw [Fin.sum_univ_two]; simp [hα]) 0
          exact one_ne_zero hz
        have hU12_dim : Module.finrank ℂ ↥(U1 ⊔ U2) = 3 := by
          have h1 : Module.finrank ℂ U1 = 2 := finrank_so3_mulVec w1 hw1_ne
          have h2 : Module.finrank ℂ U2 = 2 := finrank_so3_mulVec w2 hw2_ne
          have hlt : 2 < Module.finrank ℂ ↥(U1 ⊔ U2) := by
            by_contra hle; push Not at hle
            have e1 : U1 = U1 ⊔ U2 := Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
            have e2 : U2 = U1 ⊔ U2 := Submodule.eq_of_le_of_finrank_le le_sup_right (by omega)
            exact hU1_ne_U2 (e1.trans e2.symm)
          have hle3 : Module.finrank ℂ ↥(U1 ⊔ U2) ≤ 3 := (Submodule.finrank_le _).trans (by simp [Qudit])
          omega
        have hle3 : Module.finrank ℂ (LinearMap.range evQ0) ≤ 3 := (Submodule.finrank_le _).trans (by simp [Qudit])
        have hge3 : 3 ≤ Module.finrank ℂ (LinearMap.range evQ0) :=
          hU12_dim.symm.trans_le (Submodule.finrank_mono (sup_le hU1_le hU2_le))
        omega
      have hker_ge3 : 3 ≤ Module.finrank ℂ (LinearMap.ker evQ0) := by
        let B0 : Matrix (Fin 3) (Fin 3) ℂ := P⁻¹ * skewMat3_c ![1, 0, 0] * Q⁻¹
        have hB0_mem : B0 ∈ V₃ := hmem_so3 ![1, 0, 0]
        let fK : Qudit 3 →ₗ[ℂ] LinearMap.ker evQ0 :=
          { toFun := fun x => ⟨⟨skewMat3_c x * B0, Submodule.subset_span ⟨x, B0, hV₃_le hB0_mem, rfl⟩⟩, by
              rw [LinearMap.mem_ker]; simp only [evQ0, LinearMap.coe_mk, AddHom.coe_mk, B0, q0,
                Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQ, Matrix.mul_one]
              have hE0 : skewMat3_c ![1, 0, 0] *ᵥ Pi.single 0 (1 : ℂ) = 0 := by
                ext i; fin_cases i <;> simp [skewMat3_c, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hE0, Matrix.mulVec_zero, Matrix.mulVec_zero]⟩
            map_add' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; simp [skewMat3_c_add, Matrix.add_mul]
            map_smul' := fun _ _ => by apply Subtype.ext; apply Subtype.ext; simp [skewMat3_c_smul] }
        have hfK_inj : Function.Injective fK := by
          rw [injective_iff_map_eq_zero]; intro x hx
          have h0 : skewMat3_c x * B0 = 0 := congr_arg (fun z : LinearMap.ker evQ0 => z.val.val) hx
          -- Multiply on right by `Q *ᵥ e₁` and `Q *ᵥ e₂` → `skewMat3_c x` kills `P⁻¹ e₂` and `P⁻¹ e₁`, two indep vectors → `x = 0`!
          have h1 : skewMat3_c x *ᵥ (P⁻¹ *ᵥ Pi.single 2 1) = 0 := by
            have hm := congr_arg (· *ᵥ (Q *ᵥ Pi.single 1 1)) h0
            rw [Matrix.zero_mulVec] at hm
            simp only [B0, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQ, Matrix.mul_one] at hm
            have hE01 : skewMat3_c ![1, 0, 0] *ᵥ Pi.single 1 (1 : ℂ) = Pi.single 2 1 := by
              ext i; fin_cases i <;> simp [skewMat3_c, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
            rwa [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hE01] at hm
          have h2 : skewMat3_c x *ᵥ (P⁻¹ *ᵥ Pi.single 1 1) = 0 := by
            have hm := congr_arg (· *ᵥ (Q *ᵥ Pi.single 2 1)) h0
            rw [Matrix.zero_mulVec] at hm
            simp only [B0, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQ, Matrix.mul_one] at hm
            have hE02 : skewMat3_c ![1, 0, 0] *ᵥ Pi.single 2 (1 : ℂ) = -Pi.single 1 1 := by
              ext i; fin_cases i <;> simp [skewMat3_c, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hE02, Matrix.mulVec_neg, Matrix.mulVec_neg, neg_eq_zero] at hm
            exact hm
          -- If `x ≠ 0`, `dim ker (skewMat3_c x) = 1` (since `dim range = 2`), contradicting 2 indep vectors in `ker`!
          by_contra hx_ne
          let u1 := P⁻¹ *ᵥ Pi.single 1 (1 : ℂ); let u2 := P⁻¹ *ᵥ Pi.single 2 (1 : ℂ)
          have hli : LinearIndependent ℂ ![u1, u2] := by
            rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
            have hm := congr_arg (P *ᵥ ·) hg
            rw [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at hm
            dsimp only [u1, u2] at hm
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hm
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hP,
              Matrix.one_mulVec, Matrix.one_mulVec] at hm
            have e1 := congr_fun hm 1; have e2 := congr_fun hm 2; simp at e1 e2
            intro i; fin_cases i; exact e1; exact e2
          have hdim_ker : Module.finrank ℂ (LinearMap.ker (skewMat3_c x).mulVecLin) = 1 := by
            have hrn := LinearMap.finrank_range_add_finrank_ker (skewMat3_c x).mulVecLin
            have hrng : Module.finrank ℂ (LinearMap.range (skewMat3_c x).mulVecLin) = 2 := by
              have hEq : LinearMap.range (skewMat3_c x).mulVecLin =
                  Submodule.span ℂ {u : Qudit 3 | ∃ y : Qudit 3, u = skewMat3_c y *ᵥ x} := by
                apply le_antisymm
                · rintro _ ⟨y, rfl⟩
                  change skewMat3_c x *ᵥ y ∈ _
                  have hanti : skewMat3_c x *ᵥ y = skewMat3_c (-y) *ᵥ x := by
                    rw [skewMat3_c_mulVec, skewMat3_c_mulVec]; ext i; fin_cases i <;> simp [cross3_c] <;> ring
                  rw [hanti]; exact Submodule.subset_span ⟨-y, rfl⟩
                · rw [Submodule.span_le]; rintro _ ⟨y, rfl⟩
                  refine ⟨-y, ?_⟩
                  change skewMat3_c x *ᵥ (-y) = skewMat3_c y *ᵥ x
                  rw [skewMat3_c_mulVec, skewMat3_c_mulVec]; ext i; fin_cases i <;> simp [cross3_c] <;> ring
              rw [hEq]; exact finrank_so3_mulVec x hx_ne
            have h3 : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
            change Module.finrank ℂ (Fin 3 → ℂ) = 3 at h3
            omega
          have hle2 : 2 ≤ Module.finrank ℂ (LinearMap.ker (skewMat3_c x).mulVecLin) := by
            have hsub : Submodule.span ℂ (Set.range ![u1, u2]) ≤ LinearMap.ker (skewMat3_c x).mulVecLin := by
              rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i; exact h2; exact h1
            have := Submodule.finrank_mono hsub; rwa [finrank_span_eq_card hli, Fintype.card_fin] at this
          omega
        have hle := LinearMap.finrank_le_finrank_of_injective hfK_inj
        simpa [Qudit] using hle
      have hrn := LinearMap.finrank_range_add_finrank_ker evQ0
      change Module.finrank ℂ S_prod ≤ 4 at hdim_so3V
      omega

/-- **Unconditional `so₃` Elimination at `(dim K = 4, g_3 = 3, g_4 = 3)`**:
    If `dim opKerQ h = 4`, `dim G_3(h) = 3`, `dim G_4(h) = 3`, `IsFF1DOpenQ h 5`, and `algMulL 3` is
    equivalent to `so₃(ℂ)`, then `∀ L, IsFF1DOpenQ h L`! -/
theorem qutrit_dimK_four_g3_three_so3_ff (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 4)
    (hdim3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 3)
    (hdim4 : Module.finrank ℂ (GroundSpace1DOpenQ h 4) = 3)
    (h5 : IsFF1DOpenQ h 5)
    (b3 : Module.Basis (Fin 3) ℂ (QuadAlg (rowSpaceQ h) 3))
    (b4 : Module.Basis (Fin 3) ℂ (QuadAlg (rowSpaceQ h) 4))
    (ML : Qudit 3 →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ)
    (hML : ∀ (z : Qudit 3) (u : QuadAlg (rowSpaceQ h) 3),
      ML z *ᵥ (fun j => b3.repr u j) = fun i => b4.repr (algMulL (rowSpaceQ h) 3 z u) i)
    (P Q : Matrix (Fin 3) (Fin 3) ℂ) (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    (hskew : ∀ z : Qudit 3, (P * ML z * Q)ᵀ = -(P * ML z * Q)) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  classical
  let R := rowSpaceQ h
  -- Define `φLin : Qudit 3 →ₗ Qudit 3` so `P * ML z * Q = skewMat3_c (φLin z)`.
  let φLin : Qudit 3 →ₗ[ℂ] Qudit 3 :=
    { toFun := fun z => ![(P * ML z * Q) 2 1, (P * ML z * Q) 0 2, (P * ML z * Q) 1 0]
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp [map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp [map_smul] }
  have hφ_eq : ∀ z : Qudit 3, P * ML z * Q = skewMat3_c (φLin z) := fun z => skewMat3_c_of_skew _ (hskew z)
  by_cases hφ_inj : Function.Injective φLin
  · -- **Main Case**: `φLin : Qudit 3 ≃ₗ Qudit 3` is an isomorphism!
    have hφ_bij : Function.Bijective φLin := ⟨hφ_inj, by
      have hrn := LinearMap.finrank_range_add_finrank_ker φLin
      rw [LinearMap.ker_eq_bot.mpr hφ_inj, finrank_bot, add_zero] at hrn
      exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrn)⟩
    let φ : Qudit 3 ≃ₗ[ℂ] Qudit 3 := LinearEquiv.ofBijective φLin hφ_bij
    -- If `dim sliceSpanR3 h ≤ 2`, immediate closure by `sliceSpanR3_dim_le_two_imp_ff`!
    by_cases hKR2 : Module.finrank ℂ (sliceSpanR3 h) ≤ 2
    · exact sliceSpanR3_dim_le_two_imp_ff h hKR2 h5
    · -- Otherwise `dim sliceSpanR3 h ≥ 3`! Build the dual bases `Φ₀, Φ₁, Φ₂ ∈ G_3` and `Ψ₀, Ψ₁, Ψ₂ ∈ G_4`!
      -- First construct dual pairing `A_L ≃ₗ (G_L →ₗ ℂ)`:
      -- For `u ∈ QuadAlg R L`, `pairL u Φ := v ⬝ᵥ Φ` (well-defined since `QuadIdeal R L` annihilates `G_L`).
      have hex_dual_basis : ∀ (L : ℕ) (b : Module.Basis (Fin 3) ℂ (QuadAlg R L)),
          ∃ Φ : Fin 3 → GroundSpace1DOpenQ h L,
            LinearIndependent ℂ Φ ∧
            ∀ (i j : Fin 3) (v : QState 3 (Fin L)), (QuadIdeal R L).mkQ v = b j →
              v ⬝ᵥ (Φ i).val = if i = j then 1 else 0 := by
        intro L b
        let evA : GroundSpace1DOpenQ h L →ₗ[ℂ] (Fin 3 → ℂ) :=
          { toFun := fun ψ j => (Classical.choose (Submodule.mkQ_surjective (QuadIdeal R L) (b j))) ⬝ᵥ ψ.val
            map_add' := fun _ _ => by ext j; simp [dotProduct_add]
            map_smul' := fun _ _ => by ext j; simp [dotProduct_smul] }
        have hevA_inj : Function.Injective evA := by
          rw [injective_iff_map_eq_zero]; intro ψ hψ
          apply Subtype.ext; ext s
          let q : QuadAlg R L := (QuadIdeal R L).mkQ (Pi.single s 1)
          have hrep := (b.sum_repr q).symm
          have hdiff : Pi.single s 1 - ∑ j : Fin 3, b.repr q j •
              Classical.choose (Submodule.mkQ_surjective (QuadIdeal R L) (b j)) ∈ QuadIdeal R L := by
            rw [← Submodule.Quotient.mk_eq_zero]
            change (QuadIdeal R L).mkQ (Pi.single s 1 - ∑ j : Fin 3, b.repr q j •
              Classical.choose (Submodule.mkQ_surjective (QuadIdeal R L) (b j))) = 0
            rw [map_sub, map_sum]
            have hrhs : ∑ j : Fin 3, (QuadIdeal R L).mkQ (b.repr q j •
                Classical.choose (Submodule.mkQ_surjective (QuadIdeal R L) (b j))) = q := by
              conv_rhs => rw [hrep]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [map_smul, Classical.choose_spec (Submodule.mkQ_surjective (QuadIdeal R L) (b j))]
            change q - _ = 0
            rw [hrhs, sub_self]
          have hdot0 := dotProduct_eq_zero_of_mem_quadIdeal h hdiff ψ.2
          rw [sub_dotProduct, sum_dotProduct] at hdot0
          have hsum0 : ∑ j : Fin 3, (b.repr q j • Classical.choose (Submodule.mkQ_surjective (QuadIdeal R L) (b j))) ⬝ᵥ ψ.val = 0 :=
            Finset.sum_eq_zero fun j _ => by
              have hj : (Classical.choose (Submodule.mkQ_surjective (QuadIdeal R L) (b j))) ⬝ᵥ ψ.val = 0 :=
                congr_fun hψ j
              rw [smul_dotProduct, smul_eq_mul, hj, mul_zero]
          rw [hsum0, sub_zero] at hdot0
          simpa [dotProduct, Pi.single_apply] using hdot0
        have hevA_bij : Function.Bijective evA := ⟨hevA_inj, by
          have hrn := LinearMap.finrank_range_add_finrank_ker evA
          rw [LinearMap.ker_eq_bot.mpr hevA_inj, finrank_bot, add_zero,
            finrank_groundSpace1DOpenQ_eq_finrank_quadAlg, Module.finrank_eq_card_basis b, Fintype.card_fin] at hrn
          exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by rw [hrn]; simp))⟩
        let eG := LinearEquiv.ofBijective evA hevA_bij
        refine ⟨fun i => eG.symm (Pi.single i 1), ?_, fun i j v hv => ?_⟩
        · rw [Fintype.linearIndependent_iff]; intro g hg
          have h1 := congr_arg eG hg; rw [map_sum, map_zero] at h1
          intro i; have hi := congr_fun h1 i
          simpa [Finset.sum_apply, map_smul, Pi.single_apply, eG.apply_symm_apply] using hi
        · have hdiff : v - Classical.choose (Submodule.mkQ_surjective (QuadIdeal R L) (b j)) ∈ QuadIdeal R L := by
            rw [← Submodule.Quotient.mk_eq_zero]
            change (QuadIdeal R L).mkQ (v - Classical.choose (Submodule.mkQ_surjective (QuadIdeal R L) (b j))) = 0
            rw [map_sub, hv,
              Classical.choose_spec (Submodule.mkQ_surjective (QuadIdeal R L) (b j)), sub_self]
          have hdot0 := dotProduct_eq_zero_of_mem_quadIdeal h hdiff (eG.symm (Pi.single i 1)).2
          rw [sub_dotProduct, sub_eq_zero] at hdot0
          rw [hdot0]
          have h2 : evA (eG.symm (Pi.single i 1)) j = (Pi.single i (1 : ℂ) : Fin 3 → ℂ) j :=
            congr_fun (eG.apply_symm_apply (Pi.single i 1)) j
          simpa [evA, Pi.single_apply, eq_comm] using h2
      -- Rotate bases `b3' j := Q-transformed b3`, `b4' k := P⁻¹-transformed b4` so `algMulL (φ⁻¹ e_a) (b3' j) = ∑ k, (skewMat3_c e_a)_{k,j} • b4' k`!
      let b3' : Module.Basis (Fin 3) ℂ (QuadAlg R 3) :=
        b3.map (LinearEquiv.refl ℂ _)
      -- Actually, even simpler: define `Φ_j ∈ G_3` directly as `Q`-dual of `b3` and `Ψ_k ∈ G_4` as `P⁻¹`-dual of `b4`!
      obtain ⟨Φ_raw, hΦ_raw_li, hΦ_raw_dual⟩ := hex_dual_basis 3 b3
      obtain ⟨Ψ_raw, hΨ_raw_li, hΨ_raw_dual⟩ := hex_dual_basis 4 b4
      let Φ (j : Fin 3) : GroundSpace1DOpenQ h 3 := ∑ l : Fin 3, (Q⁻¹) j l • Φ_raw l
      let Ψ (k : Fin 3) : GroundSpace1DOpenQ h 4 := ∑ m : Fin 3, P k m • Ψ_raw m
      -- Compute `∑ a, (φ.symm (Pi.single r 1)) a * (Ψ k).val (Fin.cons a t)` for any `r, k : Fin 3`, `t : Fin 3 → Fin 3`!
      -- Claim: `∑ a, (φ.symm (Pi.single r 1)) a * (Ψ k).val (Fin.cons a t) = ∑ j, (skewMat3_c (Pi.single r 1)) k j * (Φ j).val t`!
      have hPsi_eq : ∀ (r k : Fin 3) (t : Fin 3 → Fin 3),
          ∑ a : Fin 3, (φ.symm (Pi.single r 1)) a * (Ψ k).val (Fin.cons a t) =
            ∑ j : Fin 3, (skewMat3_c (Pi.single r 1)) k j * (Φ j).val t := by
        intro r k t
        -- Both sides are dot products of `Pi.single t 1 : QState 3 (Fin 3)` with states in `G_3`!
        -- Better: expand `(QuadIdeal R 3).mkQ (Pi.single t 1) = ∑ l, α_l • b3 l`!
        let qt : QuadAlg R 3 := (QuadIdeal R 3).mkQ (Pi.single t 1)
        let α : Fin 3 → ℂ := fun l => b3.repr qt l
        have hqt_rep : qt = ∑ l : Fin 3, α l • b3 l := (b3.sum_repr qt).symm
        -- LHS = `mulLQ (φ.symm e_r) (Pi.single t 1) ⬝ᵥ Ψ k`!
        have hlhs : ∑ a : Fin 3, (φ.symm (Pi.single r 1)) a * (Ψ k).val (Fin.cons a t) =
            mulLQ (φ.symm (Pi.single r 1)) (Pi.single t 1) ⬝ᵥ (Ψ k).val := by
          let e4 : Fin 3 × (Fin 3 → Fin 3) ≃ (Fin 4 → Fin 3) :=
            { toFun := fun p => Fin.cons p.1 p.2, invFun := fun s => (s 0, Fin.tail s),
              left_inv := fun ⟨_, _⟩ => by ext <;> simp, right_inv := fun s => Fin.cons_self_tail s }
          rw [dotProduct, ← Fintype.sum_equiv e4 _ _ (fun _ => rfl), Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single t]
          · simp [e4, mulLQ]
          · intro t' _ ht'; simp [e4, mulLQ, ht']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hlhs]
        -- Compute `mulLQ z (Pi.single t 1) ⬝ᵥ (Ψ_raw m).val = (ML z *ᵥ α) m`!
        have hdot_Psi_raw : ∀ m : Fin 3,
            mulLQ (φ.symm (Pi.single r 1)) (Pi.single t 1) ⬝ᵥ (Ψ_raw m).val =
              (ML (φ.symm (Pi.single r 1)) *ᵥ α) m := fun m => by
          let q4 : QuadAlg R 4 := algMulL R 3 (φ.symm (Pi.single r 1)) qt
          have hq4_mk : (QuadIdeal R 4).mkQ (mulLQ (φ.symm (Pi.single r 1)) (Pi.single t 1)) = q4 := rfl
          have hq4_rep := (b4.sum_repr q4).symm
          have hdiff : mulLQ (φ.symm (Pi.single r 1)) (Pi.single t 1) -
              ∑ i : Fin 3, b4.repr q4 i • Classical.choose (Submodule.mkQ_surjective (QuadIdeal R 4) (b4 i)) ∈ QuadIdeal R 4 := by
            rw [← Submodule.Quotient.mk_eq_zero]
            change (QuadIdeal R 4).mkQ (mulLQ (φ.symm (Pi.single r 1)) (Pi.single t 1) -
              ∑ i : Fin 3, b4.repr q4 i • Classical.choose (Submodule.mkQ_surjective (QuadIdeal R 4) (b4 i))) = 0
            rw [map_sub, map_sum, hq4_mk]
            have hrhs : ∑ i : Fin 3, (QuadIdeal R 4).mkQ (b4.repr q4 i •
                Classical.choose (Submodule.mkQ_surjective (QuadIdeal R 4) (b4 i))) = q4 := by
              conv_rhs => rw [hq4_rep]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_smul, Classical.choose_spec (Submodule.mkQ_surjective (QuadIdeal R 4) (b4 i))]
            rw [hrhs, sub_self]
          have h0 := dotProduct_eq_zero_of_mem_quadIdeal h hdiff (Ψ_raw m).2
          rw [sub_dotProduct, sum_dotProduct, sub_eq_zero] at h0
          rw [h0]
          have hsum : ∑ i : Fin 3, (b4.repr q4 i • Classical.choose (Submodule.mkQ_surjective (QuadIdeal R 4) (b4 i))) ⬝ᵥ (Ψ_raw m).val =
              b4.repr q4 m := by
            rw [Finset.sum_eq_single m]
            · rw [smul_dotProduct, smul_eq_mul,
                hΨ_raw_dual m m _ (Classical.choose_spec (Submodule.mkQ_surjective (QuadIdeal R 4) (b4 m)))]; simp
            · intro i _ hi
              rw [smul_dotProduct, smul_eq_mul,
                hΨ_raw_dual m i _ (Classical.choose_spec (Submodule.mkQ_surjective (QuadIdeal R 4) (b4 i))),
                ite_eq_right_iff.mpr (fun e => absurd e.symm hi), mul_zero]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          rw [hsum]
          exact (congr_fun (hML (φ.symm (Pi.single r 1)) qt) m).symm
        -- Compute `(Φ_raw l).val t = α l`!
        have hPhi_raw_t : ∀ l : Fin 3, (Φ_raw l).val t = α l := fun l => by
          have hdiff : Pi.single t 1 -
              ∑ i : Fin 3, α i • Classical.choose (Submodule.mkQ_surjective (QuadIdeal R 3) (b3 i)) ∈ QuadIdeal R 3 := by
            rw [← Submodule.Quotient.mk_eq_zero]
            change (QuadIdeal R 3).mkQ (Pi.single t 1 -
              ∑ i : Fin 3, α i • Classical.choose (Submodule.mkQ_surjective (QuadIdeal R 3) (b3 i))) = 0
            rw [map_sub, map_sum]
            change qt - _ = 0
            have hrhs : ∑ i : Fin 3, (QuadIdeal R 3).mkQ (α i •
                Classical.choose (Submodule.mkQ_surjective (QuadIdeal R 3) (b3 i))) = qt := by
              conv_rhs => rw [hqt_rep]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_smul, Classical.choose_spec (Submodule.mkQ_surjective (QuadIdeal R 3) (b3 i))]
            rw [hrhs, sub_self]
          have h0 := dotProduct_eq_zero_of_mem_quadIdeal h hdiff (Φ_raw l).2
          rw [sub_dotProduct, sum_dotProduct, sub_eq_zero] at h0
          have hl : Pi.single t (1 : ℂ) ⬝ᵥ (Φ_raw l).val = (Φ_raw l).val t := by simp [dotProduct, Pi.single_apply]
          rw [← hl, h0, Finset.sum_eq_single l]
          · rw [smul_dotProduct, smul_eq_mul,
              hΦ_raw_dual l l _ (Classical.choose_spec (Submodule.mkQ_surjective (QuadIdeal R 3) (b3 l)))]; simp
          · intro i _ hi
            rw [smul_dotProduct, smul_eq_mul,
              hΦ_raw_dual l i _ (Classical.choose_spec (Submodule.mkQ_surjective (QuadIdeal R 3) (b3 i))),
              ite_eq_right_iff.mpr (fun e => absurd e.symm hi), mul_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        -- Now evaluate both sides in terms of `P, ML, Q⁻¹, α`!
        have hlhs2 : mulLQ (φ.symm (Pi.single r 1)) (Pi.single t 1) ⬝ᵥ (Ψ k).val =
            ((P * ML (φ.symm (Pi.single r 1))) *ᵥ α) k := by
          simp only [Ψ, Submodule.coe_sum, Submodule.coe_smul_of_tower, dotProduct_sum, dotProduct_smul,
            smul_eq_mul, hdot_Psi_raw]
          rw [← Matrix.mulVec_mulVec]; rfl
        have hrhs2 : ∑ j : Fin 3, (skewMat3_c (Pi.single r 1)) k j * (Φ j).val t =
            ((skewMat3_c (Pi.single r 1) * Q⁻¹) *ᵥ α) k := by
          simp only [Φ, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, hPhi_raw_t]
          rw [← Matrix.mulVec_mulVec]; rfl
        have hskew_eq : skewMat3_c (Pi.single r 1) * Q⁻¹ = P * ML (φ.symm (Pi.single r 1)) := by
          have h1 := hφ_eq (φ.symm (Pi.single r 1))
          rw [show φLin (φ.symm (Pi.single r 1)) = Pi.single r 1 from φ.apply_symm_apply _] at h1
          rw [← h1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ, Matrix.mul_one]
        rw [hlhs2, hrhs2, hskew_eq]
      -- Now form `V := span { V_mat(b, c) : b, c ∈ Fin 3 } ≤ M₃(ℂ)` where `V_mat(b, c)_{j, d} := (Φ j).val ![d, b, c]`!
      let Vmat (b c : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun j d => (Φ j).val ![d, b, c]
      let V : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) :=
        Submodule.span ℂ {B | ∃ b c : Fin 3, B = Vmat b c}
      -- Build invertible `A0 : Matrix (Fin 3) (Fin 3) ℂ` representing `φ.symm`: `A0_{r, a} = (φ.symm e_r) a`!
      let A0 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun r a => (φ.symm (Pi.single r 1)) a
      have hA0_unit : IsUnit A0.det := by
        rw [isUnit_iff_ne_zero]; intro hd0
        obtain ⟨u, hu_ne, hu0⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := A0ᵀ)).mpr (by rwa [Matrix.det_transpose])
        -- `A0ᵀ *ᵥ u = 0` means `∑ r, u r • φ.symm e_r = 0`, i.e., `φ.symm u = 0`!
        have hφu : φ.symm u = 0 := by
          have hu_exp : u = ∑ r : Fin 3, u r • Pi.single r (1 : ℂ) := by ext r'; simp [Finset.sum_apply, Pi.single_apply]
          rw [hu_exp, map_sum]; ext a
          have ha := congr_fun hu0 a
          simpa [A0, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply, map_smul, mul_comm] using ha
        exact hu_ne (φ.symm.injective (by simpa using hφu))
      -- KEY INCLUSION: For EVERY `k, b, c`, `skewMat3_c (Pi.single k 1) * Vmat b c` is `A0 * (slice of Ψ in opKerQ h)`!
      -- Wait: look at `hPsi_eq r k ![d, b, c]`:
      -- `∑ a, A0 r a * (Ψ k).val ![a, d, b, c] = ∑ j, (skewMat3_c (Pi.single r 1)) k j * (Vmat b c) j d`!
      -- Notice `(skewMat3_c (Pi.single r 1)) k j = -(skewMat3_c (Pi.single k 1)) r j` (antisymmetry of ε_{rjk})!!
      have hkey_mat : ∀ (k b c : Fin 3),
          skewMat3_c (Pi.single k 1) * Vmat b c =
            -(A0 * Matrix.of fun a d => (Ψ k).val ![a, d, b, c]) := by
        intro k b c; ext r d
        have h1 := hPsi_eq r k ![d, b, c]
        have hcons : ∀ a : Fin 3, Fin.cons (α := fun _ => Fin 3) a ![d, b, c] = ![a, d, b, c] := fun a => by
          funext i; fin_cases i <;> rfl
        simp_rw [hcons] at h1
        have hanti : ∀ j : Fin 3, (skewMat3_c (Pi.single k 1)) r j = -(skewMat3_c (Pi.single r 1)) k j := fun j => by
          fin_cases k <;> fin_cases r <;> fin_cases j <;> simp [skewMat3_c]
        simp only [Matrix.mul_apply, Matrix.neg_apply, A0, Vmat, Matrix.of_apply, hanti, neg_mul,
          Finset.sum_neg_distrib]
        rw [← h1]
      -- Therefore `dim(so₃ · V) ≤ dim(A0 * opKerQ h) = 4`!
      let toMat : TwoQudit 3 →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
        { toFun := fun M => A0 * Matrix.of fun a d => M (a, d)
          map_add' := fun M₁ M₂ => by
            have heq : (Matrix.of fun a d => (M₁ + M₂) (a, d)) =
                (Matrix.of fun a d => M₁ (a, d)) + (Matrix.of fun a d => M₂ (a, d)) := rfl
            rw [heq, Matrix.mul_add]
          map_smul' := fun α M => by
            have heq : (Matrix.of fun a d => (α • M) (a, d)) = α • (Matrix.of fun a d => M (a, d)) := rfl
            rw [heq, Matrix.mul_smul]; rfl }
      have hso3V_le : Submodule.span ℂ {M : Matrix (Fin 3) (Fin 3) ℂ | ∃ x : Qudit 3, ∃ B ∈ V, M = skewMat3_c x * B} ≤
          (opKerQ h).map toMat := by
        rw [Submodule.span_le]; rintro _ ⟨x, B, hB, rfl⟩
        have hstep_k : ∀ k : Fin 3, skewMat3_c (Pi.single k 1) * B ∈ (opKerQ h).map toMat := fun k => by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hB
          · rintro _ ⟨b, c, rfl⟩
            rw [hkey_mat k b c]
            have hslice_mem : (fun p : Fin 3 × Fin 3 => (Ψ k).val ![p.1, p.2, b, c]) ∈ opKerQ h := by
              have hsat := (applyTwoSiteQ_eq_zero_iff h (by decide : (0 : Fin 4) ≠ ⟨1, by decide⟩) (Ψ k).val).mp
                ((Ψ k).2 0 (by decide)) ![b, b, b, c]
              have heq : (fun p : Fin 3 × Fin 3 => (Ψ k).val ![p.1, p.2, b, c]) =
                  sliceQ (Ψ k).val 0 ⟨1, by decide⟩ ![b, b, b, c] := by
                ext ⟨a, d⟩; simp only [sliceQ]
                have hset : setTwoQ ![b, b, b, c] 0 ⟨1, by decide⟩ a d = ![a, d, b, c] := by
                  funext i; fin_cases i <;> simp [setTwoQ]
                rw [hset]
              rwa [heq]
            refine ⟨-(fun p : Fin 3 × Fin 3 => (Ψ k).val ![p.1, p.2, b, c]), (opKerQ h).neg_mem hslice_mem, ?_⟩
            rw [map_neg]; rfl
          · rw [Matrix.mul_zero]; exact Submodule.zero_mem _
          · intro B₁ B₂ _ _ h1 h2; rw [Matrix.mul_add]; exact Submodule.add_mem _ h1 h2
          · intro α B₁ _ h1; rw [Matrix.mul_smul]; exact Submodule.smul_mem _ α h1
        have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 + x 2 • Pi.single 2 1 := by
          ext i; fin_cases i <;> simp
        rw [hx, skewMat3_c_add, skewMat3_c_add, skewMat3_c_smul, skewMat3_c_smul, skewMat3_c_smul,
          Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hstep_k 0))
          (Submodule.smul_mem _ _ (hstep_k 1))) (Submodule.smul_mem _ _ (hstep_k 2))
      have hso3V_dim : Module.finrank ℂ
          (Submodule.span ℂ {M : Matrix (Fin 3) (Fin 3) ℂ | ∃ x : Qudit 3, ∃ B ∈ V, M = skewMat3_c x * B}) ≤ 4 :=
        (Submodule.finrank_mono hso3V_le).trans ((Submodule.finrank_map_le _ _).trans hdimK.le)
      -- Check `Φ` is a basis of `G_3(h)` (since `Φ_raw` is linearly independent and `Q⁻¹` is invertible)!
      have hΦ_li : LinearIndependent ℂ Φ := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        have hsum : ∑ l : Fin 3, (∑ j : Fin 3, g j * Q⁻¹ j l) • Φ_raw l = 0 := by
          rw [← hg]; simp only [Φ, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => by rw [Finset.sum_smul]
        have hzero := Fintype.linearIndependent_iff.mp hΦ_raw_li _ hsum
        have hmul : (Q⁻¹)ᵀ *ᵥ g = 0 := by
          ext l; simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using hzero l
        have hQinv_unit : IsUnit (Q⁻¹)ᵀ.det := by
          rw [Matrix.det_transpose, isUnit_iff_ne_zero]; intro h0
          have h1 : (Q⁻¹ * Q).det = 1 := by rw [Matrix.nonsing_inv_mul _ hQ, Matrix.det_one]
          rw [Matrix.det_mul, h0, zero_mul] at h1; exact zero_ne_one h1
        have h2 := congr_arg (Qᵀ *ᵥ ·) hmul
        rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
          Matrix.nonsing_inv_mul _ hQ, Matrix.transpose_one, Matrix.one_mulVec] at h2
        intro j; exact congr_fun h2 j
      let bΦ : Module.Basis (Fin 3) ℂ (GroundSpace1DOpenQ h 3) :=
        basisOfLinearIndependentOfCardEqFinrank hΦ_li (by simp [hdim3])
      -- Show `3 ≤ dim V` (since `dim sliceSpanR3 h ≤ dim V` and `¬ dim sliceSpanR3 h ≤ 2`)!
      have hdimV : 3 ≤ Module.finrank ℂ V := by
        let bV := Module.finBasis ℂ V
        let coeff (i : Fin (Module.finrank ℂ V)) : TwoQudit 3 :=
          fun p => bV.repr ⟨Vmat p.1 p.2, Submodule.subset_span ⟨p.1, p.2, rfl⟩⟩ i
        have hle : sliceSpanR3 h ≤ Submodule.span ℂ (Set.range coeff) := by
          rw [sliceSpanR3, Submodule.span_le]; rintro _ ⟨Θ, hΘ, d, rfl⟩
          have hrepΘ := (bΦ.sum_repr ⟨Θ, hΘ⟩).symm
          have hslice : (fun p : Fin 3 × Fin 3 => Θ ![d, p.1, p.2]) =
              ∑ i : Fin (Module.finrank ℂ V),
                (∑ j : Fin 3, bΦ.repr ⟨Θ, hΘ⟩ j * (bV i).val j d) • coeff i := by
            ext ⟨b, c⟩
            have h1 := congr_fun (congr_arg Subtype.val hrepΘ) ![d, b, c]
            have hrepV := (bV.sum_repr ⟨Vmat b c, Submodule.subset_span ⟨b, c, rfl⟩⟩).symm
            have hV_jd : ∀ j : Fin 3, (Φ j).val ![d, b, c] =
                ∑ i : Fin (Module.finrank ℂ V), coeff i (b, c) * (bV i).val j d := fun j => by
              have h2 := congr_fun (congr_fun (congr_arg Subtype.val hrepV) j) d
              simp only [Vmat, Submodule.coe_sum, Submodule.coe_smul_of_tower, Matrix.sum_apply,
                Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at h2
              exact h2
            simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, bΦ, coe_basisOfLinearIndependentOfCardEqFinrank] at h1 ⊢
            rw [h1]; simp_rw [hV_jd, Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [hslice]
          exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        have h1 : Module.finrank ℂ (sliceSpanR3 h) ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range coeff)) :=
          Submodule.finrank_mono hle
        have h2 : Module.finrank ℂ (Submodule.span ℂ (Set.range coeff)) ≤ Module.finrank ℂ V := by
          calc Module.finrank ℂ (Submodule.span ℂ (Set.range coeff))
              ≤ (Finset.univ.image coeff).card := by
                have hset : Set.range coeff = ((Finset.univ.image coeff : Finset _) : Set _) := by ext x; simp
                rw [hset]; exact (finrank_span_le_card _).trans (by simp)
            _ ≤ (Finset.univ : Finset (Fin (Module.finrank ℂ V))).card := Finset.card_image_le
            _ = Module.finrank ℂ V := Fintype.card_fin _
        omega
      -- Show `V` has no common left kernel!
      have hno_left : ∀ u : Fin 3 → ℂ, (∀ B ∈ V, Bᵀ *ᵥ u = 0) → u = 0 := by
        intro u hu
        have hdep : ∑ j : Fin 3, u j • Φ j = 0 := by
          apply Subtype.ext; ext s
          have h1 := congr_fun (hu (Vmat (s 1) (s 2)) (Submodule.subset_span ⟨s 1, s 2, rfl⟩)) (s 0)
          have hs : ![s 0, s 1, s 2] = s := by funext k; fin_cases k <;> rfl
          simp only [Vmat, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, hs,
            Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at h1 ⊢
          rw [← h1]; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        exact funext (Fintype.linearIndependent_iff.mp hΦ_li u hdep)
      -- Apply `so3_mul_subspace_dim_le_four_classify`: every `Φ_j` (hence every `Θ ∈ G_3`) has site-0 fibers in `span {r}`!
      obtain ⟨r, hr_ne, hr_V⟩ := so3_mul_subspace_dim_le_four_classify V hdimV hno_left hso3V_dim
      have hG3_left_r : ∀ Θ ∈ GroundSpace1DOpenQ h 3, ∀ b c : Fin 3,
          (fun a : Fin 3 => Θ ![a, b, c]) ∈ Submodule.span ℂ ({r} : Set (Qudit 3)) := by
        intro Θ hΘ b c
        obtain ⟨v, hv⟩ := hr_V (Vmat b c) (Submodule.subset_span ⟨b, c, rfl⟩)
        have hrepΘ := (bΦ.sum_repr ⟨Θ, hΘ⟩).symm
        rw [Submodule.mem_span_singleton]
        refine ⟨∑ j : Fin 3, bΦ.repr ⟨Θ, hΘ⟩ j * v j, ?_⟩
        ext a
        have h1 := congr_fun (congr_arg Subtype.val hrepΘ) ![a, b, c]
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, bΦ, coe_basisOfLinearIndependentOfCardEqFinrank] at h1 ⊢
        rw [h1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : (Φ j).val ![a, b, c] = v j * r a := hv j a
        rw [hj]; ring
      -- Any nonzero `Ω ∈ G_4(h)` now yields `r ⊗ r ∈ opKerQ h` in 5 lines!
      have hex_Ω : ∃ Ω ∈ GroundSpace1DOpenQ h 4, Ω ≠ 0 := by
        have hpos : 0 < Module.finrank ℂ (GroundSpace1DOpenQ h 4) := by omega
        exact (isFF1DOpenQ_iff_finrank_pos h 4).mpr hpos |> fun ⟨Ω, hne, hmem⟩ => ⟨Ω, hmem, hne⟩
      rcases hex_Ω with ⟨Ω, hΩ_mem, hΩ_ne⟩
      have hex_s : ∃ s₀ : Fin 4 → Fin 3, Ω s₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hΩ_ne (funext hall)
      rcases hex_s with ⟨s₀, hs₀⟩
      have hsnoc : (fun t : Fin 3 → Fin 3 => Ω ![t 0, t 1, t 2, s₀ 3]) ∈ GroundSpace1DOpenQ h 3 := by
        convert snoc_mem_groundSpace1DOpenQ hΩ_mem (s₀ 3) using 1
        ext t; congr 1; funext k; fin_cases k <;> rfl
      have hcons : ∀ a : Fin 3, (fun t : Fin 3 → Fin 3 => Ω ![a, t 0, t 1, t 2]) ∈ GroundSpace1DOpenQ h 3 := fun a => by
        convert cons_mem_groundSpace1DOpenQ hΩ_mem a using 1
        ext t; congr 1; funext k; fin_cases k <;> rfl
      have hα : ∀ b : Fin 3, ∃ α : ℂ, (fun a : Fin 3 => Ω ![a, b, s₀ 2, s₀ 3]) = α • r := fun b => by
        have hm := hG3_left_r _ hsnoc b (s₀ 2); rw [Submodule.mem_span_singleton] at hm
        rcases hm with ⟨α, hα⟩; exact ⟨α, hα.symm⟩
      have hβ : ∀ a : Fin 3, ∃ β : ℂ, (fun b : Fin 3 => Ω ![a, b, s₀ 2, s₀ 3]) = β • r := fun a => by
        have hm := hG3_left_r _ (hcons a) (s₀ 2) (s₀ 3); rw [Submodule.mem_span_singleton] at hm
        rcases hm with ⟨β, hβ⟩; exact ⟨β, hβ.symm⟩
      choose α hα_eq using hα
      choose β hβ_eq using hβ
      have hval_eq : ∀ a b : Fin 3, Ω ![a, b, s₀ 2, s₀ 3] = α b * r a ∧ Ω ![a, b, s₀ 2, s₀ 3] = β a * r b := fun a b =>
        ⟨by simpa using congr_fun (hα_eq b) a, by simpa using congr_fun (hβ_eq a) b⟩
      have hs₀_eq : ![s₀ 0, s₀ 1, s₀ 2, s₀ 3] = s₀ := by funext k; fin_cases k <;> rfl
      have hr0_ne : r (s₀ 0) ≠ 0 := fun h0 => hs₀ (by rw [← hs₀_eq, (hval_eq (s₀ 0) (s₀ 1)).1, h0, mul_zero])
      have hβ0_ne : β (s₀ 0) ≠ 0 := fun h0 => hs₀ (by rw [← hs₀_eq, (hval_eq (s₀ 0) (s₀ 1)).2, h0, zero_mul])
      have hrr_mem : tensorVecQ r r ∈ opKerQ h := by
        have hsat := (applyTwoSiteQ_eq_zero_iff h (by decide : (0 : Fin 4) ≠ ⟨1, by decide⟩) Ω).mp
          (hΩ_mem 0 (by decide)) s₀
        have hslice : sliceQ Ω 0 ⟨1, by decide⟩ s₀ = (β (s₀ 0) / r (s₀ 0)) • tensorVecQ r r := by
          ext ⟨a, b⟩; simp only [sliceQ, Pi.smul_apply, smul_eq_mul, tensorVecQ]
          have hset : setTwoQ s₀ 0 ⟨1, by decide⟩ a b = ![a, b, s₀ 2, s₀ 3] := by
            funext k; fin_cases k <;> simp [setTwoQ]
          rw [hset, (hval_eq a b).1]
          have hab : α b * r (s₀ 0) = β (s₀ 0) * r b := ((hval_eq (s₀ 0) b).1).symm.trans (hval_eq (s₀ 0) b).2
          field_simp [hr0_ne]; linear_combination r a * hab
        rw [hslice] at hsat
        have hcoeff : β (s₀ 0) / r (s₀ 0) ≠ 0 := div_ne_zero hβ0_ne hr0_ne
        have hinv := (opKerQ h).smul_mem (β (s₀ 0) / r (s₀ 0))⁻¹ hsat
        rwa [smul_smul, inv_mul_cancel₀ hcoeff, one_smul] at hinv
      exact (prodStateQ_ff_all_geometries h ⟨r, hr_ne, hrr_mem⟩).1
  · -- **Degenerate Case**: `φLin` is NOT injective (`dim(range φLin) ≤ 2`), so `ML` is a `(2, 1)`-compression space!
    have hdim_rng : Module.finrank ℂ (LinearMap.range φLin) ≤ 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker φLin
      have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker φLin) := by
        rw [Module.finrank_pos_iff]
        have hne : LinearMap.ker φLin ≠ ⊥ := fun hb => hφ_inj (LinearMap.ker_eq_bot.mp hb)
        obtain ⟨z, hz, hzne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        exact ⟨⟨⟨z, hz⟩, 0, fun e => hzne (congr_arg Subtype.val e)⟩⟩
      have h3 : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
      omega
    -- Embed `range φLin` into a 2D subspace `H2 ≤ Qudit 3` (`dim H2 = 2`), pick nonzero `n ⊥ H2`!
    -- Wait: for `h₁, h₂` spanning `H2`, every `x ∈ range φLin` and `u ∈ H2` satisfy `cross3_c x u ∈ span {cross3_c h₁ h₂}`!
    have hex_H2 : ∃ H2 : Submodule ℂ (Qudit 3), LinearMap.range φLin ≤ H2 ∧ Module.finrank ℂ H2 = 2 := by
      by_cases h2 : Module.finrank ℂ (LinearMap.range φLin) = 2
      · exact ⟨LinearMap.range φLin, le_rfl, h2⟩
      · obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range φLin)
        have hsum := Submodule.finrank_add_eq_of_isCompl hC
        have h3 : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
        let k := 2 - Module.finrank ℂ (LinearMap.range φLin)
        let bC := Module.finBasis ℂ C
        let T : Submodule ℂ (Qudit 3) := Submodule.span ℂ (Set.range fun j : Fin k => (bC ⟨j.val, by omega⟩ : Qudit 3))
        have hT_le : T ≤ C := Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (bC ⟨j.val, by omega⟩).2)
        have hT_dim : Module.finrank ℂ T = k := by
          have hli : LinearIndependent ℂ (fun j : Fin k => (bC ⟨j.val, by omega⟩ : Qudit 3)) :=
            (bC.linearIndependent.comp (fun j : Fin k => (⟨j.val, by omega⟩ : Fin _))
              (fun _ _ e => Fin.ext (by simpa using congr_arg Fin.val e))).map' C.subtype
              (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
          rw [finrank_span_eq_card hli, Fintype.card_fin]
        refine ⟨LinearMap.range φLin ⊔ T, le_sup_left, ?_⟩
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range φLin) T
        have hinf : LinearMap.range φLin ⊓ T = ⊥ := by
          rw [eq_bot_iff]; exact (inf_le_inf_left _ hT_le).trans hC.disjoint.le_bot
        rw [hinf, finrank_bot, add_zero, hT_dim] at hsup; omega
    rcases hex_H2 with ⟨H2, hH2_ge, hH2_dim⟩
    let bH2 : Module.Basis (Fin 2) ℂ H2 := Module.finBasisOfFinrankEq ℂ H2 hH2_dim
    let w_vec : Qudit 3 := cross3_c (bH2 0).val (bH2 1).val
    -- Pull `H2` back to `U ≤ QuadAlg R 3` (`u ↦ Q *ᵥ u_H2`) and `w := P⁻¹ *ᵥ w_vec` in `QuadAlg R 4`!
    let toA3 : Qudit 3 ≃ₗ[ℂ] QuadAlg R 3 :=
      (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 3)).symm.trans b3.repr.symm
    let Qlin : Qudit 3 ≃ₗ[ℂ] Qudit 3 :=
      { toFun := fun v => Q *ᵥ v, invFun := fun v => Q⁻¹ *ᵥ v,
        left_inv := fun v => by dsimp only; rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQ, Matrix.one_mulVec],
        right_inv := fun v => by dsimp only; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQ, Matrix.one_mulVec],
        map_add' := fun _ _ => Matrix.mulVec_add _ _ _, map_smul' := fun _ _ => Matrix.mulVec_smul _ _ _ }
    let U : Submodule ℂ (QuadAlg R 3) := (H2.map Qlin.toLinearMap).map toA3.toLinearMap
    have hU_dim : Module.finrank ℂ U = 2 := by
      rw [LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq, hH2_dim]
    let w : QuadAlg R 4 := b4.repr.symm (Finsupp.equivFunOnFinite.symm (P⁻¹ *ᵥ w_vec))
    refine qutrit_dimK_four_g3_three_comp_ff h hdimK hdim3 hdim4 U hU_dim w fun z u hu => ?_
    rcases hu with ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hx : φLin z ∈ H2 := hH2_ge ⟨z, rfl⟩
    have hrx := (bH2.sum_repr ⟨φLin z, hx⟩).symm; rw [Fin.sum_univ_two] at hrx
    have hry := (bH2.sum_repr ⟨y, hy⟩).symm; rw [Fin.sum_univ_two] at hry
    let ax0 := bH2.repr ⟨φLin z, hx⟩ 0; let ax1 := bH2.repr ⟨φLin z, hx⟩ 1
    let ay0 := bH2.repr ⟨y, hy⟩ 0; let ay1 := bH2.repr ⟨y, hy⟩ 1
    have hcross : cross3_c (φLin z) y = (ax0 * ay1 - ax1 * ay0) • w_vec := by
      have h1 : φLin z = ax0 • (bH2 0).val + ax1 • (bH2 1).val := by simpa [ax0, ax1] using congr_arg Subtype.val hrx
      have h2 : y = ay0 • (bH2 0).val + ay1 • (bH2 1).val := by simpa [ay0, ay1] using congr_arg Subtype.val hry
      rw [h1, h2]; ext i; fin_cases i <;> simp [cross3_c, w_vec] <;> ring
    rw [Submodule.mem_span_singleton]
    refine ⟨ax0 * ay1 - ax1 * ay0, ?_⟩
    apply b4.repr.injective; ext i
    have h1 := hML z (toA3 (Qlin y))
    have hcoord : (fun j => b3.repr (toA3 (Qlin y)) j) = Q *ᵥ y := by ext j; simp [toA3, Qlin]
    rw [hcoord] at h1
    have h2 : P *ᵥ (ML z *ᵥ (Q *ᵥ y)) = cross3_c (φLin z) y := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hφ_eq z, skewMat3_c_mulVec]
    have h3 := congr_arg (P⁻¹ *ᵥ ·) h2
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP, Matrix.one_mulVec, hcross, Matrix.mulVec_smul] at h3
    have h4 := congr_fun (h1.symm.trans h3) i
    simpa [w, map_smul] using h4.symm

/-- Dichotomy at `(dim K = 4, g_3 = 3, g_4 = 3, IsFF1DOpenQ h 5)`:
    Either `∀ L, IsFF1DOpenQ h L` directly (via compression or `so₃` elimination),
    OR `algMulL 3` admits an injective element, OR left 1-site slices of `G_4` land in a `≤ 2`-dim `W_L ≤ G_3`! -/
private lemma algMulL3_dichotomy_or_ff (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 4)
    (hdim3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 3)
    (hdim4 : Module.finrank ℂ (GroundSpace1DOpenQ h 4) = 3)
    (h5 : IsFF1DOpenQ h 5) :
    (∀ L : ℕ, IsFF1DOpenQ h L) ∨
    (∃ z : Qudit 3, Function.Injective (algMulL (rowSpaceQ h) 3 z)) ∨
    (∃ W_L : Submodule ℂ (QState 3 (Fin 3)), W_L ≤ GroundSpace1DOpenQ h 3 ∧
      Module.finrank ℂ W_L ≤ 2 ∧
      ∀ Ψ ∈ GroundSpace1DOpenQ h 4, ∀ a : Fin 3, (fun t : Fin 3 → Fin 3 => Ψ (Fin.cons a t)) ∈ W_L) := by
  classical
  let R := rowSpaceQ h
  have hdimA3 : Module.finrank ℂ (QuadAlg R 3) = 3 := by
    rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]; exact hdim3
  have hdimA4 : Module.finrank ℂ (QuadAlg R 4) = 3 := by
    rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]; exact hdim4
  let b3 : Module.Basis (Fin 3) ℂ (QuadAlg R 3) := Module.finBasisOfFinrankEq ℂ (QuadAlg R 3) hdimA3
  let b4 : Module.Basis (Fin 3) ℂ (QuadAlg R 4) := Module.finBasisOfFinrankEq ℂ (QuadAlg R 4) hdimA4
  let ML : Qudit 3 →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
    { toFun := fun z => Matrix.of fun i j => b4.repr (algMulL R 3 z (b3 j)) i
      map_add' := fun z₁ z₂ => by
        ext i j; simp only [Matrix.of_apply, Matrix.add_apply]
        have h1 : algMulL R 3 (z₁ + z₂) (b3 j) = algMulL R 3 z₁ (b3 j) + algMulL R 3 z₂ (b3 j) := by
          change (algMulLLin R 3 (z₁ + z₂)) (b3 j) = _; rw [map_add]; rfl
        rw [h1, map_add]; rfl
      map_smul' := fun α z => by
        ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        have h1 : algMulL R 3 (α • z) (b3 j) = α • algMulL R 3 z (b3 j) := by
          change (algMulLLin R 3 (α • z)) (b3 j) = _; rw [map_smul]; rfl
        rw [h1, map_smul]; rfl }
  have hML : ∀ (z : Qudit 3) (u : QuadAlg R 3),
      ML z *ᵥ (fun j => b3.repr u j) = fun i => b4.repr (algMulL R 3 z u) i := by
    intro z u; ext i
    have hu := (b3.sum_repr u).symm
    conv_rhs => rw [hu, map_sum, map_sum]
    have hfs : (∑ j : Fin 3, b4.repr (algMulL R 3 z (b3.repr u j • b3 j))) i =
        ∑ j : Fin 3, (b4.repr (algMulL R 3 z (b3.repr u j • b3 j))) i := by
      have hlin := congr_fun (map_sum (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 3))
        (fun j : Fin 3 => b4.repr (algMulL R 3 z (b3.repr u j • b3 j))) Finset.univ) i
      simp
    rw [hfs]
    simp only [ML, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, Matrix.of_apply,
      map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  by_cases hreg : ∃ z : Qudit 3, (ML z).det ≠ 0
  · right; left; rcases hreg with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hunit : IsUnit (ML z).det := isUnit_iff_ne_zero.mpr hz
    rw [injective_iff_map_eq_zero]; intro u hu
    have h1 := hML z u; rw [hu, map_zero] at h1
    have h2 := congr_arg ((ML z)⁻¹ *ᵥ ·) h1
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec] at h2
    have hz0 : (fun i : Fin 3 => (0 : Fin 3 →₀ ℂ) i) = 0 := rfl
    rw [hz0, Matrix.mulVec_zero] at h2
    apply b3.repr.injective; ext j
    simpa [map_zero] using congr_fun h2 j
  · push Not at hreg
    -- `ML` has NO common left kernel (since `⨆ a, range (algMulL R 3 e_a) = ⊤`)!
    have hno_left : ∀ u : Qudit 3, (∀ z : Qudit 3, (ML z)ᵀ *ᵥ u = 0) → u = 0 := by
      intro u hu
      let φ : QuadAlg R 4 →ₗ[ℂ] ℂ :=
        { toFun := fun q => ∑ i : Fin 3, u i * b4.repr q i
          map_add' := fun _ _ => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun α _ => by simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring }
      have hφ_range : ∀ (a : Fin 3) (q : QuadAlg R 3), φ (algMulL R 3 (Pi.single a 1) q) = 0 := by
        intro a q
        have h1 := hML (Pi.single a 1) q
        have h2 : ∑ i : Fin 3, u i * (ML (Pi.single a 1) *ᵥ fun j => b3.repr q j) i = 0 := by
          have heq : ∑ i : Fin 3, u i * (ML (Pi.single a 1) *ᵥ fun j => b3.repr q j) i =
              ∑ j : Fin 3, ((ML (Pi.single a 1))ᵀ *ᵥ u) j * b3.repr q j := by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          rw [heq, hu (Pi.single a 1)]; simp
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        exact (Finset.sum_congr rfl fun i _ => by rw [← congr_fun h1 i]).trans h2
      have hφ_all : ∀ q : QuadAlg R 4, φ q = 0 := by
        intro q
        have hmem : q ∈ ⨆ a : Fin 3, LinearMap.range (algMulL R 3 (Pi.single a 1)) := by
          rw [algMulL_iSup_range_eq_top]; trivial
        have hle : (⨆ a : Fin 3, LinearMap.range (algMulL R 3 (Pi.single a 1))) ≤ LinearMap.ker φ :=
          iSup_le fun a => by rintro _ ⟨q', rfl⟩; exact hφ_range a q'
        exact hle hmem
      ext i; have h1 := hφ_all (b4 i)
      simpa [φ, Module.Basis.repr_self, Finsupp.single_apply] using h1
    by_cases hck : ∃ v : Qudit 3, v ≠ 0 ∧ ∀ z : Qudit 3, ML z *ᵥ v = 0
    · right; right; rcases hck with ⟨v, hv_ne, hv0⟩
      let u₀ : QuadAlg R 3 := ∑ j : Fin 3, v j • b3 j
      have hu₀_ne : u₀ ≠ 0 := fun h0 => hv_ne (funext (Fintype.linearIndependent_iff.mp b3.linearIndependent v h0))
      have hu₀_kill : ∀ z : Qudit 3, algMulL R 3 z u₀ = 0 := fun z => by
        apply b4.repr.injective; ext i
        have h1 := hML z u₀
        have hcoord : (fun j => b3.repr u₀ j) = v := by
          ext j; simp [u₀, map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply]
        rw [hcoord, hv0 z] at h1; simpa using (congr_fun h1 i).symm
      obtain ⟨rep₀, hrep₀⟩ := Submodule.mkQ_surjective (QuadIdeal R 3) u₀
      have hrep₀_nmem : rep₀ ∉ QuadIdeal R 3 := fun hm => hu₀_ne (by rw [← hrep₀]; exact (Submodule.Quotient.mk_eq_zero _).mpr hm)
      let evalR : GroundSpace1DOpenQ h 3 →ₗ[ℂ] ℂ :=
        { toFun := fun Φ => rep₀ ⬝ᵥ Φ.val
          map_add' := fun _ _ => by simp [dotProduct_add]
          map_smul' := fun _ _ => by simp [dotProduct_smul] }
      have heval_ne : evalR ≠ 0 := by
        obtain ⟨Φ, hΦ, hdot⟩ := exists_groundState_dot_ne_zero h hrep₀_nmem
        intro h0; exact hdot (congr_arg (fun g : GroundSpace1DOpenQ h 3 →ₗ[ℂ] ℂ => g ⟨Φ, hΦ⟩) h0)
      let W_L : Submodule ℂ (QState 3 (Fin 3)) := (LinearMap.ker evalR).map (GroundSpace1DOpenQ h 3).subtype
      refine ⟨W_L, by rintro _ ⟨Φ, _, rfl⟩; exact Φ.2, ?_, fun Ψ hΨ a => ?_⟩
      · rw [← (Submodule.equivMapOfInjective (GroundSpace1DOpenQ h 3).subtype Subtype.val_injective _).finrank_eq]
        have hrn := LinearMap.finrank_range_add_finrank_ker evalR
        rw [hdim3] at hrn
        have hr_pos : 0 < Module.finrank ℂ (LinearMap.range evalR) := by
          rw [Module.finrank_pos_iff]
          have hex : ∃ Φ, evalR Φ ≠ 0 := by by_contra hall; push Not at hall; exact heval_ne (LinearMap.ext hall)
          rcases hex with ⟨Φ, hΦ⟩; exact ⟨⟨⟨evalR Φ, Φ, rfl⟩, 0, fun e => hΦ (congr_arg Subtype.val e)⟩⟩
        omega
      · refine ⟨⟨fun t => Ψ (Fin.cons a t), cons_mem_groundSpace1DOpenQ hΨ a⟩, ?_, rfl⟩
        change rep₀ ⬝ᵥ (fun t => Ψ (Fin.cons a t)) = 0
        have hmul_ideal : mulLQ (Pi.single a 1) rep₀ ∈ QuadIdeal R 4 := by
          rw [← Submodule.Quotient.mk_eq_zero]
          change algMulL R 3 (Pi.single a 1) ((QuadIdeal R 3).mkQ rep₀) = 0
          rw [hrep₀]; exact hu₀_kill (Pi.single a 1)
        have h0 := dotProduct_eq_zero_of_mem_quadIdeal h hmul_ideal hΨ
        have hpair : mulLQ (Pi.single a 1) rep₀ ⬝ᵥ Ψ = rep₀ ⬝ᵥ (fun t => Ψ (Fin.cons a t)) := by
          let e4 : Fin 3 × (Fin 3 → Fin 3) ≃ (Fin 4 → Fin 3) :=
            { toFun := fun p => Fin.cons p.1 p.2, invFun := fun s => (s 0, Fin.tail s),
              left_inv := fun ⟨_, _⟩ => by ext <;> simp, right_inv := fun s => Fin.cons_self_tail s }
          rw [dotProduct, dotProduct, ← Fintype.sum_equiv e4 _ _ (fun _ => rfl), Fintype.sum_prod_type]
          rw [Finset.sum_eq_single a]
          · refine Finset.sum_congr rfl fun t _ => by simp [e4, mulLQ]
          · intro a' _ ha'; refine Finset.sum_eq_zero fun t _ => by simp [e4, mulLQ, Pi.single_apply, ha']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rwa [← hpair]
    · -- No common left or right kernel → `singular_mat3_space_classification` → compression OR `so₃`!
      left; push Not at hck
      have hno_right : ∀ v : Qudit 3, (∀ z : Qudit 3, ML z *ᵥ v = 0) → v = 0 := fun v hv => by
        by_contra hv_ne; exact hck v hv_ne |> fun ⟨z, hz⟩ => hz (hv z)
      rcases singular_mat3_space_classification ML hreg hno_right hno_left with
          ⟨U_v, hdimUv, w_v, hcomp⟩ | ⟨P, Q, hP, hQ, hskew⟩
      · let toA3 : Qudit 3 ≃ₗ[ℂ] QuadAlg R 3 :=
          (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 3)).symm.trans b3.repr.symm
        let U : Submodule ℂ (QuadAlg R 3) := U_v.map toA3.toLinearMap
        have hdimU : Module.finrank ℂ U = 2 := by rw [LinearEquiv.finrank_map_eq, hdimUv]
        let w : QuadAlg R 4 := b4.repr.symm (Finsupp.equivFunOnFinite.symm w_v)
        refine qutrit_dimK_four_g3_three_comp_ff h hdimK hdim3 hdim4 U hdimU w fun z u hu => ?_
        rcases hu with ⟨v, hv, rfl⟩
        have hm := hcomp z v hv; rw [Submodule.mem_span_singleton] at hm
        rcases hm with ⟨α, hα⟩; rw [Submodule.mem_span_singleton]; refine ⟨α, ?_⟩
        apply b4.repr.injective; ext i
        have h1 := hML z (toA3 v)
        have hcoord : (fun j => b3.repr (toA3 v) j) = v := by ext j; simp [toA3]
        rw [hcoord] at h1
        have h2 := congr_fun (h1.symm.trans hα.symm) i
        simpa [w, map_smul] using h2.symm
      · exact qutrit_dimK_four_g3_three_so3_ff h hdimK hdim3 hdim4 h5 b3 b4 ML hML P Q hP hQ hskew

/-- **100% Unconditional Complete Branch-3 (`g_3 = 3`) Closure for Qutrit Rank 5 (`dim K = 4`)**:
    For EVERY qutrit interaction `h : TwoQuditOp 3` with `dim opKerQ h = 4` and `dim G_3(h) = 3`,
    if EITHER `IsFF1DOpenQ h 6` OR `IsFF1DPeriodicQ h 5`, then `∀ L, IsFF1DOpenQ h L`! -/
theorem qutrit_dimK_four_g3_three_complete_ff (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 4)
    (hdim3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 3)
    (hff : IsFF1DOpenQ h 6 ∨ IsFF1DPeriodicQ h 5) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  by_cases h4le2 : Module.finrank ℂ (GroundSpace1DOpenQ h 4) ≤ 2
  · rcases hff with h6 | hper5
    · exact ff6_dim_le_two_branch_ff h h6 (Or.inr (Or.inl h4le2))
    · exact per5_dim_le_two_branch_ff h hper5 (Or.inr h4le2)
  · by_cases h4ge4 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 4)
    · exact qutrit_dimK_four_g3_three_g4_ge_four_ff h hdimK hdim3 h4ge4 hff
    · have hdim4 : Module.finrank ℂ (GroundSpace1DOpenQ h 4) = 3 := by omega
      have h5 : IsFF1DOpenQ h 5 := by
        rcases hff with h6 | hper5
        · exact isFF1DOpenQ_mono (by decide : 5 ≤ 6) h6
        · exact isFF1DOpenQ_of_isFF1DPeriodicQ_c h hper5
      rcases algMulL3_dichotomy_or_ff h hdimK hdim3 hdim4 h5 with hdone | hL_dich
      · exact hdone
      · have h5_rev : IsFF1DOpenQ (revOp h) 5 := (isFF1DOpenQ_revOp_iff h 5).mpr h5
        rcases algMulL3_dichotomy_or_ff (revOp h) (by rw [finrank_opKerQ_revOp_c, hdimK])
            (by rw [finrank_gs_revOp_c, hdim3]) (by rw [finrank_gs_revOp_c, hdim4]) h5_rev with hdone_rev | hR_dich_rev
        · intro L; exact (isFF1DOpenQ_revOp_iff h L).mp (hdone_rev L)
        · -- Translate `revOp h`'s left dichotomy back to `h`'s right dichotomy!
          have hrr : revOp (revOp h) = h := by ext ⟨a, b⟩ ⟨c, e⟩; simp [revOp]
          have hR_dich : (∃ z : Qudit 3, Function.Injective (algMulR (rowSpaceQ h) 3 z)) ∨
              (∃ W_R : Submodule ℂ (QState 3 (Fin 3)), W_R ≤ GroundSpace1DOpenQ h 3 ∧
                Module.finrank ℂ W_R ≤ 2 ∧
                ∀ Ψ ∈ GroundSpace1DOpenQ h 4, ∀ c : Fin 3, (fun t : Fin 3 → Fin 3 => Ψ (Fin.snoc t c)) ∈ W_R) := by
            rcases hR_dich_rev with ⟨z, hz_inj⟩ | ⟨W_L_rev, hWLr_le, hWLr_dim, hWLr_mem⟩
            · left; refine ⟨z, ?_⟩
              -- `algMulL (revOp h) 3 z` injective implies `algMulR h 3 z` injective!
              have hsurj := contractFirst_surjective_of_algMulL_inj (revOp h) hz_inj
              rw [injective_iff_map_eq_zero]; intro u hu
              obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal (rowSpaceQ h) 3) u
              rw [algMulR_mkQ] at hu
              change Submodule.Quotient.mk (p := QuadIdeal (rowSpaceQ h) 4) (mulRQ z v) = 0 at hu
              rw [Submodule.Quotient.mk_eq_zero] at hu
              change Submodule.Quotient.mk (p := QuadIdeal (rowSpaceQ h) 3) v = 0
              rw [Submodule.Quotient.mk_eq_zero]
              by_contra hnm
              obtain ⟨Φ, hΦ, hdot⟩ := exists_groundState_dot_ne_zero h hnm
              have hΦ_rev : (fun s : Fin 3 → Fin 3 => Φ (fun i => s i.rev)) ∈ GroundSpace1DOpenQ (revOp h) 3 :=
                rev_mem_gs_c hΦ
              obtain ⟨Ψ, hΨ, hΨ_eq⟩ := hsurj _ hΦ_rev
              have hΨ_orig : (fun s : Fin 4 → Fin 3 => Ψ (fun i => s i.rev)) ∈ GroundSpace1DOpenQ h 4 := by
                have := rev_mem_gs_c hΨ; rwa [hrr] at this
              have hzero := dotProduct_eq_zero_of_mem_quadIdeal h hu hΨ_orig
              apply hdot; rw [← hzero]
              simp only [dotProduct, mulRQ]
              let e : (Fin 4 → Fin 3) ≃ (Fin 3 → Fin 3) × Fin 3 :=
                { toFun := fun s => (Fin.init s, s 3), invFun := fun p => Fin.snoc p.1 p.2,
                  left_inv := fun s => Fin.snoc_init_self s,
                  right_inv := fun ⟨u, c⟩ => Prod.ext (by ext i; fin_cases i <;> rfl) (by rfl) }
              rw [Fintype.sum_equiv e _ (fun p => v p.1 * z p.2 * Ψ (fun i => Fin.snoc (α := fun _ => Fin 3) p.1 p.2 i.rev))
                (fun s => by
                  have hsn : Fin.snoc (α := fun _ => Fin 3) (Fin.init s) (s 3) = s := Fin.snoc_init_self s
                  simp only [e, Equiv.coe_fn_mk, hsn]; rfl)]
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun s _ => ?_
              have h1 := hΨ_eq (fun i => s i.rev)
              have hrev_s : (fun i : Fin 3 => (fun j : Fin 3 => s j.rev) i.rev) = s := by funext i; simp
              rw [hrev_s] at h1
              rw [← h1, Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => ?_
              have hidx : (fun i : Fin 4 => Fin.snoc (α := fun _ => Fin 3) s c i.rev) =
                  Fin.cons (α := fun _ => Fin 3) c (fun i : Fin 3 => s i.rev) := by
                funext i; fin_cases i <;> rfl
              rw [hidx]; ring
            · right
              let rev3 : QState 3 (Fin 3) ≃ₗ[ℂ] QState 3 (Fin 3) :=
                { toFun := fun Φ s => Φ (fun i => s i.rev), invFun := fun Φ s => Φ (fun i => s i.rev),
                  left_inv := fun _ => by ext s; simp, right_inv := fun _ => by ext s; simp,
                  map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
              refine ⟨W_L_rev.map rev3.toLinearMap, ?_, by rw [LinearEquiv.finrank_map_eq]; exact hWLr_dim, fun Ψ hΨ c => ?_⟩
              · rintro _ ⟨Φ, hΦ, rfl⟩; have := rev_mem_gs_c (hWLr_le hΦ); rwa [hrr] at this
              · refine ⟨fun t => (fun s : Fin 4 → Fin 3 => Ψ (fun i => s i.rev)) (Fin.cons c t), hWLr_mem _ (rev_mem_gs_c hΨ) c, ?_⟩
                ext t; change Ψ (fun i : Fin 4 => (Fin.cons (α := fun _ => Fin 3) c (fun j : Fin 3 => t j.rev)) i.rev) = Ψ (Fin.snoc t c)
                congr 1; funext k; fin_cases k <;> rfl
          exact qutrit_dimK_four_g3_three_non_so3_ff_or_per5 h hdimK hdim3 hdim4 hff hL_dich hR_dich

end PU2
