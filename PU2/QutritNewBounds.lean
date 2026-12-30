module

public import PU2.QutritCert
public import PU2.QutritRankUpper

@[expose] public section


/-!
# PU2.QutritNewBounds: Exact Rank-Stratified Qutrit (`d = 3`) Lower Bounds & Separations

Provides pure-kernel, fully verified proofs (standard Lean logic only) of sharp rank-stratified
1D and 2D frustration-freeness lower bounds for qutrits (`d = 3`), completing the formal rank table
alongside `PU2.QutritRankUpper` (`r = 9, 8, 7, 6` exact open upper bounds & `r = 7` periodic) and
`PU2.QutritBounds` (`r = 3` open `≥ 14` & periodic `≥ 11`):

1. **Qutrit Rank-6 (`dim K = 3`) 1D & 2D Periodic Lower Bound `≥ 4`**
   (`qutrit_rank_six_1d_periodic_lower_4`, `qutrit_rank_six_2d_periodic_lower_4`):
   Realized by the antisymmetric subspace `K = Λ²(ℂ³) = so₃(ℂ)` (`hQutritAntiSym`), which is
   periodic FF at `L = 2, 3` (via `|01⟩ - |10⟩` and the Levi-Civita determinant state `ε_{abc}`)
   and open/periodic frustrated at `L = 4` (by pigeonhole on `Λ⁴(ℂ³) = 0`), establishing a strict
   periodic cutoff separation between rank `7` (`= 3`, `PU2.QutritRankUpper`) and rank `6` (`≥ 4`).

2. **Qutrit Rank-5 (`dim K = 4`) 1D & 2D Open Lower Bound `≥ 6`**
   (`qutrit_rank_five_1d_open_lower_6`, `qutrit_rank_five_2d_open_lower_6`):
   Realized by an explicit 7-nonzero `{-1, 0, 1}` rank-5 PSD interaction `hQutritRank5Open`,
   open FF at `L = 5` (certified by exact integer graded matrices `dims = [1, 3, 4, 3, 2, 1]`)
   and frustrated at `L = 6` (certified by a 7-element reduced noncommutative Gröbner basis).

3. **Qutrit Rank-5 (`dim K = 4`) 1D & 2D Periodic Lower Bound `≥ 5` + Open-vs-Periodic Separation**
   (`qutrit_rank_five_1d_periodic_lower_5`, `qutrit_rank_five_2d_periodic_lower_5`):
   Realized by an explicit 7-nonzero `{-1, 0, 1}` rank-5 PSD interaction `hQutritRank5Per` that is:
   - Open FF on **EVERY** chain length `L ≥ 0` (via `|0202…⟩`),
   - Periodic FF on EVERY even ring `L ≥ 2` (including `L = 2, 4`) AND on `L = 3` (explicit 7-term
     cyclically symmetric ring state),
   - Periodic **frustrated** at `L = 5` (certified by a 9-element GB and 3 wrap-around dual certs).

4. **Qutrit Rank-4 (`dim K = 5`) 1D & 2D Open Lower Bound `≥ 8`**
   (`qutrit_rank_four_1d_open_lower_8`, `qutrit_rank_four_2d_open_lower_8`):
   Realized by an explicit 7-nonzero `{-1, 0, 1}` rank-4 PSD interaction `hQutritRank4Open`,
   open FF at `L = 7` (certified by exact integer graded matrices `dims = [1, 3, 5, 6, 6, 5, 3, 1]`)
   and frustrated at `L = 8` (certified by an 8-element reduced noncommutative Gröbner basis).
-/

namespace PU2

set_option maxRecDepth 20000

open scoped BigOperators Matrix ComplexOrder

private def matOfListNB {m n : ℕ} (rows : List (List ℤ)) : Fin m → Fin n → ℤ :=
  fun i j => (rows.getD i.val []).getD j.val 0

private lemma int_rel_add_zero (a b : ℤ) (h : a + b = 0) : (a : ℂ) + (b : ℂ) = 0 := by
  exact_mod_cast h

private lemma int_rel_sub_zero (a b : ℤ) (h : a + -b = 0) : (a : ℂ) - (b : ℂ) = 0 := by
  have h' : (a : ℂ) + -(b : ℂ) = 0 := by exact_mod_cast h
  linear_combination h'

private lemma int_rel_add_sub_zero (a b c : ℤ) (h : a + (b + -c) = 0) :
    (a : ℂ) + (b : ℂ) - (c : ℂ) = 0 := by
  have h' : (a : ℂ) + ((b : ℂ) + -(c : ℂ)) = 0 := by exact_mod_cast h
  linear_combination h'

private lemma satisfiesPoly_of_scale_nb {L : ℕ} (ψ : QState 3 (Fin L)) (deg : ℕ) (P : Poly3)
    (scale : ℤ) (hscale : scale ≠ 0)
    (h : SatisfiesPoly ψ deg (P.map fun (c, u) => (scale * c, u))) :
    SatisfiesPoly ψ deg P := by
  intro p hp s
  have h1 := h p hp s
  have hmul : evalPoly ψ p s (P.map fun (c, u) => (scale * c, u)) =
      (scale : ℂ) * evalPoly ψ p s P := by
    clear h h1
    induction P with
    | nil => simp [evalPoly]
    | cons hd tl ih =>
      rcases hd with ⟨c, u⟩
      simp only [List.map_cons, evalPoly, ih, Int.cast_mul]; ring
  rw [hmul] at h1
  exact (mul_eq_zero.mp h1).resolve_left (Int.cast_ne_zero.mpr hscale)

private lemma patchWord_pair_nb {L : ℕ} (s : Fin L → Fin 3) (p : ℕ) (hp : p + 2 ≤ L) (a b : Fin 3) :
    patchWord s p [a, b] = setTwoQ s ⟨p, by omega⟩ ⟨p + 1, by omega⟩ a b := by
  ext i
  simp only [patchWord, setTwoQ, List.length_cons, List.length_nil]
  by_cases h1 : i = ⟨p, by omega⟩
  · subst h1; simp
  · by_cases h2 : i = ⟨p + 1, by omega⟩
    · subst h2; simp [h1]
    · have hnot : ¬ (p ≤ i.val ∧ i.val < p + 2) := by
        intro ⟨ha, hb⟩
        by_cases he : i.val = p
        · exact h1 (Fin.ext he)
        · exact h2 (Fin.ext (by dsimp; omega))
      simp [h1, h2, hnot]

/-! ### Part 1: Qutrit Rank-6 (`dim K = 3`) 1D & 2D Periodic Lower Bound `≥ 4` (`K = Λ²(ℂ³)`) -/

/-- Six symmetric relation vectors cutting out the antisymmetric subspace `K = Λ²(ℂ³) = so₃(ℂ)`:
    `|00⟩, |01⟩ + |10⟩, |02⟩ + |20⟩, |11⟩, |12⟩ + |21⟩, |22⟩`. -/
def rQutritAntiSym : Fin 6 → TwoQudit 3
  | 0 => fun p => if p = (0, 0) then 1 else 0
  | 1 => fun p => if p = (0, 1) ∨ p = (1, 0) then 1 else 0
  | 2 => fun p => if p = (0, 2) ∨ p = (2, 0) then 1 else 0
  | 3 => fun p => if p = (1, 1) then 1 else 0
  | 4 => fun p => if p = (1, 2) ∨ p = (2, 1) then 1 else 0
  | 5 => fun p => if p = (2, 2) then 1 else 0

/-- Explicit rank-6 PSD two-qutrit interaction with kernel `Λ²(ℂ³)`. -/
def hQutritAntiSym : TwoQuditOp 3 := sumRankOneOpQ rQutritAntiSym

lemma hQutritAntiSym_posSemidef : hQutritAntiSym.PosSemidef :=
  posSemidef_sumRankOneOpQ rQutritAntiSym

lemma mem_opKerQ_hQutritAntiSym_iff (v : TwoQudit 3) :
    v ∈ opKerQ hQutritAntiSym ↔
      v (0, 0) = 0 ∧
      v (0, 1) + v (1, 0) = 0 ∧
      v (0, 2) + v (2, 0) = 0 ∧
      v (1, 1) = 0 ∧
      v (1, 2) + v (2, 1) = 0 ∧
      v (2, 2) = 0 := by
  rw [hQutritAntiSym, mem_opKerQ_sumRankOneOpQ_iff]
  have h0 : star (rQutritAntiSym 0) ⬝ᵥ v = v (0, 0) := by
    simp [dotProduct, rQutritAntiSym]
  have h1 : star (rQutritAntiSym 1) ⬝ᵥ v = v (0, 1) + v (1, 0) := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, rQutritAntiSym]
  have h2 : star (rQutritAntiSym 2) ⬝ᵥ v = v (0, 2) + v (2, 0) := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, rQutritAntiSym]
  have h3 : star (rQutritAntiSym 3) ⬝ᵥ v = v (1, 1) := by
    simp [dotProduct, rQutritAntiSym]
  have h4 : star (rQutritAntiSym 4) ⬝ᵥ v = v (1, 2) + v (2, 1) := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, rQutritAntiSym]
  have h5 : star (rQutritAntiSym 5) ⬝ᵥ v = v (2, 2) := by
    simp [dotProduct, rQutritAntiSym]
  constructor
  · intro hall
    exact ⟨by simpa [h0] using hall 0, by simpa [h1] using hall 1, by simpa [h2] using hall 2,
      by simpa [h3] using hall 3, by simpa [h4] using hall 4, by simpa [h5] using hall 5⟩
  · rintro ⟨e0, e1, e2, e3, e4, e5⟩ k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h0, e0]
    · rw [h1, e1]
    · rw [h2, e2]
    · rw [h3, e3]
    · rw [h4, e4]
    · rw [h5, e5]

lemma mem_opKerQ_hQutritAntiSym_antisym {v : TwoQudit 3} (hv : v ∈ opKerQ hQutritAntiSym)
    (a b : Fin 3) : v (a, b) = -v (b, a) := by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := (mem_opKerQ_hQutritAntiSym_iff v).mp hv
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · simp [e0]
  · exact eq_neg_of_add_eq_zero_left e1
  · exact eq_neg_of_add_eq_zero_left e2
  · exact eq_neg_of_add_eq_zero_right e1
  · simp [e3]
  · exact eq_neg_of_add_eq_zero_left e4
  · exact eq_neg_of_add_eq_zero_right e2
  · exact eq_neg_of_add_eq_zero_right e4
  · simp [e5]

lemma finrank_rowSpaceQ_hQutritAntiSym : Module.finrank ℂ (rowSpaceQ hQutritAntiSym) = 6 := by
  let e : opKerQ hQutritAntiSym ≃ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun v => ![v.val (0, 1), v.val (0, 2), v.val (1, 2)]
      invFun := fun c =>
        ⟨fun p =>
          if p = (0, 1) then c 0
          else if p = (1, 0) then -c 0
          else if p = (0, 2) then c 1
          else if p = (2, 0) then -c 1
          else if p = (1, 2) then c 2
          else if p = (2, 1) then -c 2
          else 0,
         (mem_opKerQ_hQutritAntiSym_iff _).mpr (by simp)⟩
      left_inv := fun v => by
        obtain ⟨e0, e1, e2, e3, e4, e5⟩ := (mem_opKerQ_hQutritAntiSym_iff v.val).mp v.2
        apply Subtype.ext; ext ⟨a, b⟩
        have h10 : v.val (1, 0) = -v.val (0, 1) := eq_neg_of_add_eq_zero_right e1
        have h20 : v.val (2, 0) = -v.val (0, 2) := eq_neg_of_add_eq_zero_right e2
        have h21 : v.val (2, 1) = -v.val (1, 2) := eq_neg_of_add_eq_zero_right e4
        fin_cases a <;> fin_cases b <;> simp [e0, e3, e5, h10, h20, h21]
      right_inv := fun c => by ext i; fin_cases i <;> simp
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
  have hker : Module.finrank ℂ (opKerQ hQutritAntiSym) = 3 := by
    rw [e.finrank_eq]; simp
  have h1 := finrank_opKerQ_add_rowSpaceQ hQutritAntiSym
  omega

/-- `hQutritAntiSym` is 1D periodic FF at `L = 2` via `|01⟩ - |10⟩`. -/
theorem isFF1DPeriodicQ_hQutritAntiSym_2 : IsFF1DPeriodicQ hQutritAntiSym 2 := by
  let ψ : QState 3 (Fin 2) := fun s =>
    if s 0 = 0 ∧ s 1 = 1 then 1 else if s 0 = 1 ∧ s 1 = 0 then -1 else 0
  refine ⟨ψ, ?_, fun i => ?_⟩
  · intro h0
    have h1 := congr_fun h0 ![0, 1]
    simp [ψ] at h1
  · rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · change applyTwoSiteQ hQutritAntiSym 0 1 ψ = 0
      rw [applyTwoSiteQ_eq_zero_iff hQutritAntiSym (by decide : (0 : Fin 2) ≠ 1)]
      intro t; rw [mem_opKerQ_hQutritAntiSym_iff]
      simp [sliceQ, ψ, setTwoQ]
    · change applyTwoSiteQ hQutritAntiSym 1 0 ψ = 0
      rw [applyTwoSiteQ_eq_zero_iff hQutritAntiSym (by decide : (1 : Fin 2) ≠ 0)]
      intro t; rw [mem_opKerQ_hQutritAntiSym_iff]
      simp [sliceQ, ψ, setTwoQ]

/-- Levi-Civita determinant state `ε_{abc}` certifying 1D periodic FF of `hQutritAntiSym` at `L = 3`. -/
private def leviCivita3 : QState 3 (Fin 3) := fun s =>
  match s 0, s 1, s 2 with
  | 0, 1, 2 => 1
  | 1, 2, 0 => 1
  | 2, 0, 1 => 1
  | 0, 2, 1 => -1
  | 2, 1, 0 => -1
  | 1, 0, 2 => -1
  | _, _, _ => 0

theorem isFF1DPeriodicQ_hQutritAntiSym_3 : IsFF1DPeriodicQ hQutritAntiSym 3 := by
  refine ⟨leviCivita3, ?_, fun i => ?_⟩
  · intro h0
    have h1 := congr_fun h0 ![0, 1, 2]
    simp [leviCivita3] at h1
  · have hc : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x => by fin_cases x <;> simp
    rcases hc i with rfl | rfl | rfl
    · change applyTwoSiteQ hQutritAntiSym 0 1 leviCivita3 = 0
      rw [applyTwoSiteQ_eq_zero_iff hQutritAntiSym (by decide : (0 : Fin 3) ≠ 1)]
      intro t; rw [mem_opKerQ_hQutritAntiSym_iff]
      rcases hc (t 2) with h | h | h <;> simp [sliceQ, leviCivita3, setTwoQ, h]
    · change applyTwoSiteQ hQutritAntiSym 1 2 leviCivita3 = 0
      rw [applyTwoSiteQ_eq_zero_iff hQutritAntiSym (by decide : (1 : Fin 3) ≠ 2)]
      intro t; rw [mem_opKerQ_hQutritAntiSym_iff]
      rcases hc (t 0) with h | h | h <;> simp [sliceQ, leviCivita3, setTwoQ, h]
    · change applyTwoSiteQ hQutritAntiSym 2 0 leviCivita3 = 0
      rw [applyTwoSiteQ_eq_zero_iff hQutritAntiSym (by decide : (2 : Fin 3) ≠ 0)]
      intro t; rw [mem_opKerQ_hQutritAntiSym_iff]
      rcases hc (t 1) with h | h | h <;> simp [sliceQ, leviCivita3, setTwoQ, h]

/-- `hQutritAntiSym` is 1D open (hence periodic) frustrated at `L = 4` (`Λ⁴(ℂ³) = 0`). -/
theorem not_isFF1DOpenQ_hQutritAntiSym_4 : ¬ IsFF1DOpenQ hQutritAntiSym 4 := by
  rintro ⟨ψ, hψ, hsat⟩
  have hadj_swap : ∀ (i : Fin 4) (hi : i.val + 1 < 4) (s : Fin 4 → Fin 3),
      ψ s = -ψ (setTwoQ s i ⟨i.val + 1, hi⟩ (s ⟨i.val + 1, hi⟩) (s i)) := by
    intro i hi s
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    have hker := ((applyTwoSiteQ_eq_zero_iff hQutritAntiSym hne ψ).mp (hsat i hi)) s
    have hanti := mem_opKerQ_hQutritAntiSym_antisym hker (s i) (s ⟨i.val + 1, hi⟩)
    simp only [sliceQ] at hanti
    have hself : setTwoQ s i ⟨i.val + 1, hi⟩ (s i) (s ⟨i.val + 1, hi⟩) = s := by
      ext k; simp only [setTwoQ]; split_ifs with h1 h2
      · rw [h1]
      · rw [h2]
      · rfl
    rwa [hself] at hanti
  have hadj_eq : ∀ (i : Fin 4) (hi : i.val + 1 < 4) (s : Fin 4 → Fin 3),
      s i = s ⟨i.val + 1, hi⟩ → ψ s = 0 := by
    intro i hi s heq
    have hs := hadj_swap i hi s
    have hself : setTwoQ s i ⟨i.val + 1, hi⟩ (s ⟨i.val + 1, hi⟩) (s i) = s := by
      ext k; simp only [setTwoQ]; split_ifs with h1 h2
      · rw [h1, heq]
      · rw [h2, heq]
      · rfl
    rw [hself] at hs
    have h2 : (2 : ℂ) * ψ s = 0 := by linear_combination hs
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  apply hψ
  ext s
  have hpig : s 0 = s 1 ∨ s 1 = s 2 ∨ s 2 = s 3 ∨ s 0 = s 2 ∨ s 1 = s 3 ∨ s 0 = s 3 := by
    by_contra h
    push Not at h
    have h0 := (s 0).isLt; have h1 := (s 1).isLt; have h2 := (s 2).isLt; have h3 := (s 3).isLt
    have hne : ∀ x y : Fin 3, x ≠ y → x.val ≠ y.val := fun x y hxy hv => hxy (Fin.ext hv)
    have n01 := hne _ _ h.1
    have n12 := hne _ _ h.2.1
    have n23 := hne _ _ h.2.2.1
    have n02 := hne _ _ h.2.2.2.1
    have n13 := hne _ _ h.2.2.2.2.1
    have n03 := hne _ _ h.2.2.2.2.2
    omega
  rcases hpig with h01 | h12 | h23 | h02 | h13 | h03
  · exact hadj_eq 0 (by decide) s h01
  · exact hadj_eq 1 (by decide) s h12
  · exact hadj_eq 2 (by decide) s h23
  · have hsw : ψ s = -ψ (setTwoQ s 0 1 (s 1) (s 0)) := hadj_swap 0 (by decide) s
    have h0 : ψ (setTwoQ s 0 1 (s 1) (s 0)) = 0 :=
      hadj_eq 1 (by decide) _ (by simp [setTwoQ, h02])
    rw [hsw, h0, neg_zero]; rfl
  · have hsw : ψ s = -ψ (setTwoQ s 1 2 (s 2) (s 1)) := hadj_swap 1 (by decide) s
    have h0 : ψ (setTwoQ s 1 2 (s 2) (s 1)) = 0 :=
      hadj_eq 2 (by decide) _ (by simp [setTwoQ, h13])
    rw [hsw, h0, neg_zero]; rfl
  · let s1 := setTwoQ s 0 1 (s 1) (s 0)
    have hsw1 : ψ s = -ψ s1 := hadj_swap 0 (by decide) s
    have hs1_13 : s1 1 = s1 3 := by simp [s1, setTwoQ, h03]
    have hsw2 : ψ s1 = -ψ (setTwoQ s1 1 2 (s1 2) (s1 1)) := hadj_swap 1 (by decide) s1
    have h0 : ψ (setTwoQ s1 1 2 (s1 2) (s1 1)) = 0 :=
      hadj_eq 2 (by decide) _ (by simp [setTwoQ, hs1_13])
    rw [hsw1, hsw2, h0, neg_zero, neg_zero]; rfl

theorem not_isFF1DPeriodicQ_hQutritAntiSym_4 : ¬ IsFF1DPeriodicQ hQutritAntiSym 4 := by
  rintro ⟨ψ, hψ, hsat⟩
  apply not_isFF1DOpenQ_hQutritAntiSym_4
  refine ⟨ψ, hψ, fun i hi => ?_⟩
  have h := hsat i
  have hmod : (⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = ⟨i.val + 1, hi⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hi)
  rwa [hmod] at h

/-- **Theorem (Qutrit Rank-6 1D Periodic Cutoff Lower Bound `≥ 4`)**:
    Strictly separates qutrit rank `6` (`dim K = 3`, periodic cutoff `≥ 4`) from
    qutrit rank `7` (`dim K = 2`, exact periodic cutoff `= 3` in `PU2.QutritRankUpper`). -/
theorem qutrit_rank_six_1d_periodic_lower_4 :
    ∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (rowSpaceQ h) = 6 ∧
      (∀ L : ℕ, 2 ≤ L → L ≤ 3 → IsFF1DPeriodicQ h L) ∧ ¬ IsFF1DPeriodicQ h 4 := by
  refine ⟨hQutritAntiSym, hQutritAntiSym_posSemidef, finrank_rowSpaceQ_hQutritAntiSym, ?_,
    not_isFF1DPeriodicQ_hQutritAntiSym_4⟩
  intro L h2 h3
  interval_cases L
  · exact isFF1DPeriodicQ_hQutritAntiSym_2
  · exact isFF1DPeriodicQ_hQutritAntiSym_3

/-- **Corollary (Qutrit Rank-6 2D Periodic Cutoff Lower Bound `≥ 4`)**. -/
theorem qutrit_rank_six_2d_periodic_lower_4 :
    ∃ hH hV : TwoQuditOp 3, hH.PosSemidef ∧ hV.PosSemidef ∧
      Module.finrank ℂ (rowSpaceQ hH) = 6 ∧
      (∀ L : ℕ, 2 ≤ L → L ≤ 3 → IsFF2DPeriodicQ hH hV L) ∧ ¬ IsFF2DPeriodicQ hH hV 4 := by
  obtain ⟨h, hpsd, hrk, hff, hfr⟩ := qutrit_rank_six_1d_periodic_lower_4
  exact ⟨h, 0, hpsd, Matrix.PosSemidef.zero, hrk,
    fun L h2 h3 => (isFF2DPeriodicQ_zeroV_iff h h2).mpr (hff L h2 h3),
    fun h2d => hfr ((isFF2DPeriodicQ_zeroV_iff h (by omega)).mp h2d)⟩


/-! ### Part 2: Qutrit Rank-5 (`dim K = 4`) 1D & 2D Open Lower Bound `≥ 6` -/

/-- Five 7-nonzero `{-1, 0, 1}` relation vectors defining `hQutritRank5Open`:
    `xx = 0`, `xy = 0`, `xz + yz = 0`, `yy - zx = 0`, `zz = 0`. -/
def rQutritRank5Open : Fin 5 → TwoQudit 3
  | 0 => fun p => if p = (0, 0) then 1 else 0
  | 1 => fun p => if p = (0, 1) then 1 else 0
  | 2 => fun p => if p = (0, 2) ∨ p = (1, 2) then 1 else 0
  | 3 => fun p => if p = (1, 1) then 1 else if p = (2, 0) then -1 else 0
  | 4 => fun p => if p = (2, 2) then 1 else 0

/-- Explicit rank-5 PSD two-qutrit interaction achieving 1D open cutoff lower bound `≥ 6`. -/
def hQutritRank5Open : TwoQuditOp 3 := sumRankOneOpQ rQutritRank5Open

lemma hQutritRank5Open_posSemidef : hQutritRank5Open.PosSemidef :=
  posSemidef_sumRankOneOpQ rQutritRank5Open

lemma mem_opKerQ_hQutritRank5Open_iff (v : TwoQudit 3) :
    v ∈ opKerQ hQutritRank5Open ↔
      v (0, 0) = 0 ∧
      v (0, 1) = 0 ∧
      v (1, 2) + v (0, 2) = 0 ∧
      v (1, 1) - v (2, 0) = 0 ∧
      v (2, 2) = 0 := by
  rw [hQutritRank5Open, mem_opKerQ_sumRankOneOpQ_iff]
  have h0 : star (rQutritRank5Open 0) ⬝ᵥ v = v (0, 0) := by
    simp [dotProduct, rQutritRank5Open]
  have h1 : star (rQutritRank5Open 1) ⬝ᵥ v = v (0, 1) := by
    simp [dotProduct, rQutritRank5Open]
  have h2 : star (rQutritRank5Open 2) ⬝ᵥ v = v (1, 2) + v (0, 2) := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, rQutritRank5Open]; ring
  have h3 : star (rQutritRank5Open 3) ⬝ᵥ v = v (1, 1) - v (2, 0) := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, rQutritRank5Open]; ring
  have h4 : star (rQutritRank5Open 4) ⬝ᵥ v = v (2, 2) := by
    simp [dotProduct, rQutritRank5Open]
  constructor
  · intro hall
    exact ⟨by simpa [h0] using hall 0, by simpa [h1] using hall 1, by simpa [h2] using hall 2,
      by simpa [h3] using hall 3, by simpa [h4] using hall 4⟩
  · rintro ⟨e0, e1, e2, e3, e4⟩ k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · rw [h0, e0]
    · rw [h1, e1]
    · rw [h2, e2]
    · rw [h3, e3]
    · rw [h4, e4]

lemma finrank_rowSpaceQ_hQutritRank5Open : Module.finrank ℂ (rowSpaceQ hQutritRank5Open) = 5 := by
  let e : opKerQ hQutritRank5Open ≃ₗ[ℂ] (Fin 4 → ℂ) :=
    { toFun := fun v => ![v.val (0, 2), v.val (1, 0), v.val (1, 1), v.val (2, 1)]
      invFun := fun c =>
        ⟨fun p =>
          if p = (0, 2) then c 0
          else if p = (1, 2) then -c 0
          else if p = (1, 0) then c 1
          else if p = (1, 1) ∨ p = (2, 0) then c 2
          else if p = (2, 1) then c 3
          else 0,
         (mem_opKerQ_hQutritRank5Open_iff _).mpr (by simp)⟩
      left_inv := fun v => by
        obtain ⟨e0, e1, e2, e3, e4⟩ := (mem_opKerQ_hQutritRank5Open_iff v.val).mp v.2
        apply Subtype.ext; ext ⟨a, b⟩
        have h12 : v.val (1, 2) = -v.val (0, 2) := eq_neg_of_add_eq_zero_left e2
        have h20 : v.val (2, 0) = v.val (1, 1) := (sub_eq_zero.mp e3).symm
        fin_cases a <;> fin_cases b <;> simp [e0, e1, e4, h12, h20]
      right_inv := fun c => by ext i; fin_cases i <;> simp
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
  have hker : Module.finrank ℂ (opKerQ hQutritRank5Open) = 4 := by
    rw [e.finrank_eq]; simp
  have h1 := finrank_opKerQ_add_rowSpaceQ hQutritRank5Open
  omega

private def r5OpenDims : Fin 6 → ℕ := ![1, 3, 4, 3, 2, 1]

private def r5OpenMData : Fin 5 → Fin 3 → List (List ℤ)
  | ⟨0, _⟩, ⟨0, _⟩ => [[1, 0, 0]]
  | ⟨0, _⟩, ⟨1, _⟩ => [[0, 1, 0]]
  | ⟨0, _⟩, ⟨2, _⟩ => [[0, 0, 1]]
  | ⟨1, _⟩, ⟨0, _⟩ => [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 1, 0]]
  | ⟨1, _⟩, ⟨1, _⟩ => [[0, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
  | ⟨1, _⟩, ⟨2, _⟩ => [[0, -1, 0, 0], [0, 1, 0, 0], [0, 0, 0, 0]]
  | ⟨2, _⟩, ⟨0, _⟩ => [[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 1, 0]]
  | ⟨2, _⟩, ⟨1, _⟩ => [[0, 0, 0], [1, 0, 0], [0, 0, 0], [0, 0, 0]]
  | ⟨2, _⟩, ⟨2, _⟩ => [[0, 0, 1], [0, 0, 0], [0, 0, -1], [0, 0, 1]]
  | ⟨3, _⟩, ⟨0, _⟩ => [[1, 0], [0, 0], [0, 0]]
  | ⟨3, _⟩, ⟨1, _⟩ => [[0, 0], [0, 0], [0, 1]]
  | ⟨3, _⟩, ⟨2, _⟩ => [[0, 0], [0, 0], [0, 0]]
  | ⟨4, _⟩, ⟨0, _⟩ => [[0], [1]]
  | ⟨4, _⟩, ⟨1, _⟩ => [[0], [0]]
  | ⟨4, _⟩, ⟨2, _⟩ => [[0], [0]]

private def r5OpenM (k : Fin 5) (c : Fin 3) :
    Fin (r5OpenDims k.castSucc) → Fin (r5OpenDims k.succ) → ℤ :=
  matOfListNB (r5OpenMData k c)

private def r5OpenE0 : Fin (r5OpenDims 0) → ℤ := fun _ => 1
private def r5OpenTau : Fin (r5OpenDims (Fin.last 5)) → ℤ := fun _ => 1

private def r5OpenRel0 : List (ℤ × Fin 3 × Fin 3) := [(1, 0, 0)]
private def r5OpenRel1 : List (ℤ × Fin 3 × Fin 3) := [(1, 0, 1)]
private def r5OpenRel2 : List (ℤ × Fin 3 × Fin 3) := [(1, 1, 2), (1, 0, 2)]
private def r5OpenRel3 : List (ℤ × Fin 3 × Fin 3) := [(1, 1, 1), (-1, 2, 0)]
private def r5OpenRel4 : List (ℤ × Fin 3 × Fin 3) := [(1, 2, 2)]

private lemma r5Open_bond_0 :
    (∀ r c, evalRelList (fun a b => matMul (r5OpenM ⟨0, by decide⟩ a) (r5OpenM ⟨1, by decide⟩ b) r c) r5OpenRel0 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r5OpenM ⟨0, by decide⟩ a) (r5OpenM ⟨1, by decide⟩ b) r c) r5OpenRel1 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r5OpenM ⟨0, by decide⟩ a) (r5OpenM ⟨1, by decide⟩ b) r c) r5OpenRel2 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r5OpenM ⟨0, by decide⟩ a) (r5OpenM ⟨1, by decide⟩ b) r c) r5OpenRel3 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r5OpenM ⟨0, by decide⟩ a) (r5OpenM ⟨1, by decide⟩ b) r c) r5OpenRel4 = 0) := by
  decide

private lemma r5Open_bond_1 :
    (∀ r c, evalRelList (fun a b => matMul (r5OpenM ⟨1, by decide⟩ a) (r5OpenM ⟨2, by decide⟩ b) r c) r5OpenRel0 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r5OpenM ⟨1, by decide⟩ a) (r5OpenM ⟨2, by decide⟩ b) r c) r5OpenRel1 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r5OpenM ⟨1, by decide⟩ a) (r5OpenM ⟨2, by decide⟩ b) r c) r5OpenRel2 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r5OpenM ⟨1, by decide⟩ a) (r5OpenM ⟨2, by decide⟩ b) r c) r5OpenRel3 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r5OpenM ⟨1, by decide⟩ a) (r5OpenM ⟨2, by decide⟩ b) r c) r5OpenRel4 = 0) := by
  decide

private lemma r5Open_bond_2 :
    (∀ r c, evalRelList (fun a b => matMul (r5OpenM ⟨2, by decide⟩ a) (r5OpenM ⟨3, by decide⟩ b) r c) r5OpenRel0 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r5OpenM ⟨2, by decide⟩ a) (r5OpenM ⟨3, by decide⟩ b) r c) r5OpenRel1 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r5OpenM ⟨2, by decide⟩ a) (r5OpenM ⟨3, by decide⟩ b) r c) r5OpenRel2 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r5OpenM ⟨2, by decide⟩ a) (r5OpenM ⟨3, by decide⟩ b) r c) r5OpenRel3 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r5OpenM ⟨2, by decide⟩ a) (r5OpenM ⟨3, by decide⟩ b) r c) r5OpenRel4 = 0) := by
  decide

private lemma r5Open_bond_3 :
    (∀ r c, evalRelList (fun a b => matMul (r5OpenM ⟨3, by decide⟩ a) (r5OpenM ⟨4, by decide⟩ b) r c) r5OpenRel0 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r5OpenM ⟨3, by decide⟩ a) (r5OpenM ⟨4, by decide⟩ b) r c) r5OpenRel1 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r5OpenM ⟨3, by decide⟩ a) (r5OpenM ⟨4, by decide⟩ b) r c) r5OpenRel2 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r5OpenM ⟨3, by decide⟩ a) (r5OpenM ⟨4, by decide⟩ b) r c) r5OpenRel3 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r5OpenM ⟨3, by decide⟩ a) (r5OpenM ⟨4, by decide⟩ b) r c) r5OpenRel4 = 0) := by
  decide

private lemma r5Open_bond_all (i : Fin 5) (hi : i.val + 1 < 5) :
    (∀ r c, evalRelList (fun a b => matMul (r5OpenM i a) (r5OpenM ⟨i.val + 1, hi⟩ b) r c) r5OpenRel0 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r5OpenM i a) (r5OpenM ⟨i.val + 1, hi⟩ b) r c) r5OpenRel1 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r5OpenM i a) (r5OpenM ⟨i.val + 1, hi⟩ b) r c) r5OpenRel2 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r5OpenM i a) (r5OpenM ⟨i.val + 1, hi⟩ b) r c) r5OpenRel3 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r5OpenM i a) (r5OpenM ⟨i.val + 1, hi⟩ b) r c) r5OpenRel4 = 0) := by
  rcases i with ⟨iv, hiv⟩
  dsimp only at hi
  have hiv4 : iv < 4 := by omega
  interval_cases iv
  · exact r5Open_bond_0
  · exact r5Open_bond_1
  · exact r5Open_bond_2
  · exact r5Open_bond_3

private lemma r5Open_w5_ne_zero :
    evalGradedFast r5OpenDims r5OpenM r5OpenE0 r5OpenTau (listToFin3 5 [2, 1, 2, 1, 0]) ≠ 0 := by
  decide

/-- `hQutritRank5Open` is 1D open frustration-free at `L = 5`. -/
theorem isFF1DOpenQ_hQutritRank5Open_5 : IsFF1DOpenQ hQutritRank5Open 5 := by
  let ψ : QState 3 (Fin 5) := fun s => ((evalGraded r5OpenDims r5OpenM r5OpenE0 r5OpenTau s : ℤ) : ℂ)
  refine ⟨ψ, ?_, ?_⟩
  · intro h0
    have hval := congr_fun h0 (listToFin3 5 [2, 1, 2, 1, 0])
    exact r5Open_w5_ne_zero (by rw [evalGradedFast_eq]; exact Int.cast_eq_zero.mp hval)
  · intro i hi
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    rw [applyTwoSiteQ_eq_zero_iff hQutritRank5Open hne]
    intro t
    rw [mem_opKerQ_hQutritRank5Open_iff]
    have hb := r5Open_bond_all i hi
    have hz0 := evalGraded_bond_rel_zero r5OpenDims r5OpenM r5OpenE0 r5OpenTau i hi r5OpenRel0 hb.1 t
    have hz1 := evalGraded_bond_rel_zero r5OpenDims r5OpenM r5OpenE0 r5OpenTau i hi r5OpenRel1 hb.2.1 t
    have hz2 := evalGraded_bond_rel_zero r5OpenDims r5OpenM r5OpenE0 r5OpenTau i hi r5OpenRel2 hb.2.2.1 t
    have hz3 := evalGraded_bond_rel_zero r5OpenDims r5OpenM r5OpenE0 r5OpenTau i hi r5OpenRel3 hb.2.2.2.1 t
    have hz4 := evalGraded_bond_rel_zero r5OpenDims r5OpenM r5OpenE0 r5OpenTau i hi r5OpenRel4 hb.2.2.2.2 t
    simp only [r5OpenRel0, r5OpenRel1, r5OpenRel2, r5OpenRel3, r5OpenRel4,
      evalRelList, one_mul, neg_mul, add_zero] at hz0 hz1 hz2 hz3 hz4
    simp only [sliceQ, ψ]
    exact ⟨Int.cast_eq_zero.mpr hz0, Int.cast_eq_zero.mpr hz1, int_rel_add_zero _ _ hz2,
      int_rel_sub_zero _ _ hz3, Int.cast_eq_zero.mpr hz4⟩

private def ordR5Open : Fin 3 → ℕ | 0 => 0 | 1 => 2 | 2 => 1

private def r5OpenGB_0 : Poly3 := [(1, [0, 0])]
private def r5OpenGB_1 : Poly3 := [(1, [0, 1])]
private def r5OpenGB_2 : Poly3 := [(1, [1, 2]), (1, [0, 2])]
private def r5OpenGB_3 : Poly3 := [(1, [1, 1]), (-1, [2, 0])]
private def r5OpenGB_4 : Poly3 := [(1, [2, 2])]
private def r5OpenGB_5 : Poly3 := [(1, [0, 2, 0])]
private def r5OpenGB_6 : Poly3 := [(1, [1, 0, 2]), (1, [2, 0, 2])]

private def r5OpenGBList : List (ℕ × Poly3) := [
  (2, r5OpenGB_0), (2, r5OpenGB_1), (2, r5OpenGB_2), (2, r5OpenGB_3), (2, r5OpenGB_4),
  (3, r5OpenGB_5), (3, r5OpenGB_6)
]

private def r5OpenCert_5 : List (ℤ × ℕ × List (Fin 3) × List (Fin 3)) :=
  [(1, 1, [], [1]), (-1, 3, [0], [])]
private lemma r5OpenCert_5_ok :
    validComb 3 (r5OpenGBList.take 5) r5OpenCert_5 = true ∧
    WordTrie.addComb (r5OpenGBList.take 5) r5OpenCert_5 .empty =
      normPoly (r5OpenGB_5.map fun (c, u) => (1 * c, u)) := by decide

private def r5OpenCert_6 : List (ℤ × ℕ × List (Fin 3) × List (Fin 3)) :=
  [(-1, 3, [], [2]), (1, 2, [1], [])]
private lemma r5OpenCert_6_ok :
    validComb 3 (r5OpenGBList.take 6) r5OpenCert_6 = true ∧
    WordTrie.addComb (r5OpenGBList.take 6) r5OpenCert_6 .empty =
      normPoly (r5OpenGB_6.map fun (c, u) => (1 * c, u)) := by decide

private def r5OpenB : ℕ → List (List (Fin 3))
  | 0 => [[]]
  | 1 => [[0], [1], [2]]
  | 2 => [[0, 2], [1, 0], [2, 0], [2, 1]]
  | 3 => [[0, 2, 1], [2, 0, 2], [2, 1, 0]]
  | 4 => [[0, 2, 1, 0], [2, 0, 2, 1]]
  | 5 => [[2, 0, 2, 1, 0]]
  | _ => []

private lemma r5OpenRules_valid :
    (r5OpenGBList.map Prod.snd).all (isValidRule ordR5Open) = true := by decide

private lemma r5OpenB_steps :
    ∀ k < 6, checkPrefixStep ((r5OpenGBList.map Prod.snd).filterMap fun P => P.head?.map Prod.snd)
      (r5OpenB k) (r5OpenB (k + 1)) = true := by
  intro k hk
  interval_cases k <;> decide

/-- `hQutritRank5Open` is 1D open frustrated at `L = 6`. -/
theorem not_isFF1DOpenQ_hQutritRank5Open_6 : ¬ IsFF1DOpenQ hQutritRank5Open 6 := by
  rintro ⟨ψ, hψ, hsat⟩
  have hbase : ∀ (p : ℕ) (hp : p + 2 ≤ 6) (s : Fin 6 → Fin 3),
      ψ (patchWord s p [0, 0]) = 0 ∧
      ψ (patchWord s p [0, 1]) = 0 ∧
      ψ (patchWord s p [1, 2]) + ψ (patchWord s p [0, 2]) = 0 ∧
      ψ (patchWord s p [1, 1]) - ψ (patchWord s p [2, 0]) = 0 ∧
      ψ (patchWord s p [2, 2]) = 0 := by
    intro p hp s
    have hne : (⟨p, by omega⟩ : Fin 6) ≠ ⟨p + 1, by omega⟩ := by
      intro e; have := congr_arg Fin.val e; simp at this
    have hker := ((applyTwoSiteQ_eq_zero_iff hQutritRank5Open hne ψ).mp
      (hsat ⟨p, by omega⟩ (by dsimp; omega))) s
    rw [mem_opKerQ_hQutritRank5Open_iff] at hker
    simpa only [sliceQ, patchWord_pair_nb s p hp] using hker
  have hg0 : SatisfiesPoly ψ 2 r5OpenGB_0 := fun p hp s => by
    simp only [r5OpenGB_0, evalPoly, Int.cast_one, one_mul, add_zero]; exact (hbase p hp s).1
  have hg1 : SatisfiesPoly ψ 2 r5OpenGB_1 := fun p hp s => by
    simp only [r5OpenGB_1, evalPoly, Int.cast_one, one_mul, add_zero]; exact (hbase p hp s).2.1
  have hg2 : SatisfiesPoly ψ 2 r5OpenGB_2 := fun p hp s => by
    have h := (hbase p hp s).2.2.1
    simp only [r5OpenGB_2, evalPoly, Int.cast_one, one_mul, add_zero]; linear_combination h
  have hg3 : SatisfiesPoly ψ 2 r5OpenGB_3 := fun p hp s => by
    have h := (hbase p hp s).2.2.2.1
    simp only [r5OpenGB_3, evalPoly, Int.cast_one, Int.cast_neg, one_mul, neg_mul, add_zero]
    linear_combination h
  have hg4 : SatisfiesPoly ψ 2 r5OpenGB_4 := fun p hp s => by
    simp only [r5OpenGB_4, evalPoly, Int.cast_one, one_mul, add_zero]; exact (hbase p hp s).2.2.2.2
  have hg5 : SatisfiesPoly ψ 3 r5OpenGB_5 := by
    refine satisfiesPoly_of_scale_nb ψ 3 r5OpenGB_5 1 (by decide) ?_
    refine satisfiesPoly_of_cert ψ 3 (r5OpenGBList.take 5) ?_ r5OpenCert_5 _ r5OpenCert_5_ok.1 r5OpenCert_5_ok.2
    intro k d P hk
    have hklt : k < 5 := by
      by_contra hge
      have hlen : (r5OpenGBList.take 5).length ≤ k := by simp [r5OpenGBList]; omega
      rw [List.getElem?_eq_none hlen] at hk; cases hk
    interval_cases k <;> simp only [r5OpenGBList, List.take, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hk <;> rcases hk with ⟨rfl, rfl⟩
    · exact hg0
    · exact hg1
    · exact hg2
    · exact hg3
    · exact hg4
  have hg6 : SatisfiesPoly ψ 3 r5OpenGB_6 := by
    refine satisfiesPoly_of_scale_nb ψ 3 r5OpenGB_6 1 (by decide) ?_
    refine satisfiesPoly_of_cert ψ 3 (r5OpenGBList.take 6) ?_ r5OpenCert_6 _ r5OpenCert_6_ok.1 r5OpenCert_6_ok.2
    intro k d P hk
    have hklt : k < 6 := by
      by_contra hge
      have hlen : (r5OpenGBList.take 6).length ≤ k := by simp [r5OpenGBList]; omega
      rw [List.getElem?_eq_none hlen] at hk; cases hk
    interval_cases k <;> simp only [r5OpenGBList, List.take, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hk <;> rcases hk with ⟨rfl, rfl⟩
    · exact hg0
    · exact hg1
    · exact hg2
    · exact hg3
    · exact hg4
    · exact hg5
  apply hψ
  refine state_eq_zero_of_gb_and_basis ordR5Open ψ (r5OpenGBList.map Prod.snd) ?_ ?_ r5OpenB
    (by decide) r5OpenB_steps ?_
  · intro P hP; exact List.all_eq_true.mp r5OpenRules_valid P hP
  · intro P hP
    simp only [r5OpenGBList, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hg0
    · exact hg1
    · exact hg2
    · exact hg3
    · exact hg4
    · exact hg5
    · exact hg6
  · intro w hw; simp [r5OpenB] at hw

/-- **Theorem (Qutrit Rank-5 1D Open Cutoff Lower Bound `≥ 6`)**. -/
theorem qutrit_rank_five_1d_open_lower_6 :
    ∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (rowSpaceQ h) = 5 ∧
      IsFF1DOpenQ h 5 ∧ ¬ IsFF1DOpenQ h 6 :=
  ⟨hQutritRank5Open, hQutritRank5Open_posSemidef, finrank_rowSpaceQ_hQutritRank5Open,
    isFF1DOpenQ_hQutritRank5Open_5, not_isFF1DOpenQ_hQutritRank5Open_6⟩

/-- **Corollary (Qutrit Rank-5 2D Open Cutoff Lower Bound `≥ 6`)**. -/
theorem qutrit_rank_five_2d_open_lower_6 :
    ∃ hH hV : TwoQuditOp 3, hH.PosSemidef ∧ hV.PosSemidef ∧
      Module.finrank ℂ (rowSpaceQ hH) = 5 ∧
      IsFF2DOpenQ hH hV 5 ∧ ¬ IsFF2DOpenQ hH hV 6 :=
  ⟨hQutritRank5Open, 0, hQutritRank5Open_posSemidef, Matrix.PosSemidef.zero,
    finrank_rowSpaceQ_hQutritRank5Open,
    (isFF2DOpenQ_zeroV_iff hQutritRank5Open (by omega)).mpr isFF1DOpenQ_hQutritRank5Open_5,
    fun h => not_isFF1DOpenQ_hQutritRank5Open_6
      ((isFF2DOpenQ_zeroV_iff hQutritRank5Open (by omega)).mp h)⟩


/-! ### Part 3: Qutrit Rank-5 (`dim K = 4`) 1D & 2D Periodic Lower Bound `≥ 5` + Separation -/

/-- Five 7-nonzero `{-1, 0, 1}` relation vectors defining `hQutritRank5Per`:
    `xx - zz = 0`, `yx = 0`, `yy = 0`, `yz + zz = 0`, `zy = 0`. -/
def rQutritRank5Per : Fin 5 → TwoQudit 3
  | 0 => fun p => if p = (0, 0) then 1 else if p = (2, 2) then -1 else 0
  | 1 => fun p => if p = (1, 0) then 1 else 0
  | 2 => fun p => if p = (1, 1) then 1 else 0
  | 3 => fun p => if p = (1, 2) ∨ p = (2, 2) then 1 else 0
  | 4 => fun p => if p = (2, 1) then 1 else 0

/-- Explicit rank-5 PSD two-qutrit interaction achieving 1D periodic cutoff lower bound `≥ 5`
    while remaining 1D open frustration-free at EVERY chain length `L ≥ 0`. -/
def hQutritRank5Per : TwoQuditOp 3 := sumRankOneOpQ rQutritRank5Per

lemma hQutritRank5Per_posSemidef : hQutritRank5Per.PosSemidef :=
  posSemidef_sumRankOneOpQ rQutritRank5Per

lemma mem_opKerQ_hQutritRank5Per_iff (v : TwoQudit 3) :
    v ∈ opKerQ hQutritRank5Per ↔
      v (0, 0) - v (2, 2) = 0 ∧
      v (1, 0) = 0 ∧
      v (1, 1) = 0 ∧
      v (1, 2) + v (2, 2) = 0 ∧
      v (2, 1) = 0 := by
  rw [hQutritRank5Per, mem_opKerQ_sumRankOneOpQ_iff]
  have h0 : star (rQutritRank5Per 0) ⬝ᵥ v = v (0, 0) - v (2, 2) := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, rQutritRank5Per]; ring
  have h1 : star (rQutritRank5Per 1) ⬝ᵥ v = v (1, 0) := by
    simp [dotProduct, rQutritRank5Per]
  have h2 : star (rQutritRank5Per 2) ⬝ᵥ v = v (1, 1) := by
    simp [dotProduct, rQutritRank5Per]
  have h3 : star (rQutritRank5Per 3) ⬝ᵥ v = v (1, 2) + v (2, 2) := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, rQutritRank5Per]
  have h4 : star (rQutritRank5Per 4) ⬝ᵥ v = v (2, 1) := by
    simp [dotProduct, rQutritRank5Per]
  constructor
  · intro hall
    exact ⟨by simpa [h0] using hall 0, by simpa [h1] using hall 1, by simpa [h2] using hall 2,
      by simpa [h3] using hall 3, by simpa [h4] using hall 4⟩
  · rintro ⟨e0, e1, e2, e3, e4⟩ k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · rw [h0, e0]
    · rw [h1, e1]
    · rw [h2, e2]
    · rw [h3, e3]
    · rw [h4, e4]

lemma finrank_rowSpaceQ_hQutritRank5Per : Module.finrank ℂ (rowSpaceQ hQutritRank5Per) = 5 := by
  let e : opKerQ hQutritRank5Per ≃ₗ[ℂ] (Fin 4 → ℂ) :=
    { toFun := fun v => ![v.val (0, 1), v.val (0, 2), v.val (2, 0), v.val (2, 2)]
      invFun := fun c =>
        ⟨fun p =>
          if p = (0, 1) then c 0
          else if p = (0, 2) then c 1
          else if p = (2, 0) then c 2
          else if p = (0, 0) ∨ p = (2, 2) then c 3
          else if p = (1, 2) then -c 3
          else 0,
         (mem_opKerQ_hQutritRank5Per_iff _).mpr (by simp)⟩
      left_inv := fun v => by
        obtain ⟨e0, e1, e2, e3, e4⟩ := (mem_opKerQ_hQutritRank5Per_iff v.val).mp v.2
        apply Subtype.ext; ext ⟨a, b⟩
        have h00 : v.val (0, 0) = v.val (2, 2) := sub_eq_zero.mp e0
        have h12 : v.val (1, 2) = -v.val (2, 2) := eq_neg_of_add_eq_zero_left e3
        fin_cases a <;> fin_cases b <;> simp [e1, e2, e4, h00, h12]
      right_inv := fun c => by ext i; fin_cases i <;> simp
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
  have hker : Module.finrank ℂ (opKerQ hQutritRank5Per) = 4 := by
    rw [e.finrank_eq]; simp
  have h1 := finrank_opKerQ_add_rowSpaceQ hQutritRank5Per
  omega

/-- Alternating product state `|0202…⟩` proves `hQutritRank5Per` is 1D open FF for EVERY `L ≥ 0`. -/
theorem isFF1DOpenQ_hQutritRank5Per_all (L : ℕ) : IsFF1DOpenQ hQutritRank5Per L := by
  let w : Fin L → Fin 3 := fun i => if i.val % 2 = 0 then 0 else 2
  let ψ : QState 3 (Fin L) := fun s => if s = w then 1 else 0
  refine ⟨ψ, fun h0 => by simpa [ψ] using congr_fun h0 w, fun i hi => ?_⟩
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  rw [applyTwoSiteQ_eq_zero_iff hQutritRank5Per hne]
  intro t
  rw [mem_opKerQ_hQutritRank5Per_iff]
  have hpair : ∀ a b : Fin 3, (a, b) ≠ (w i, w ⟨i.val + 1, hi⟩) →
      sliceQ ψ i ⟨i.val + 1, hi⟩ t (a, b) = 0 := by
    intro a b hab
    simp only [sliceQ, ψ, ite_eq_right_iff]
    intro heq; exfalso; apply hab
    have ha : a = w i := by have := congr_fun heq i; simpa [setTwoQ_first] using this
    have hb : b = w ⟨i.val + 1, hi⟩ := by
      have := congr_fun heq ⟨i.val + 1, hi⟩; simpa [setTwoQ_second _ hne] using this
    exact Prod.ext ha hb
  have hmod : (w i, w ⟨i.val + 1, hi⟩) = (0, 2) ∨ (w i, w ⟨i.val + 1, hi⟩) = (2, 0) := by
    have hm : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
    rcases hm with h | h
    · left; exact Prod.ext (by simp [w, h]) (by simp [w]; omega)
    · right; exact Prod.ext (by simp [w, h]) (by simp [w]; omega)
  rcases hmod with h | h <;>
    refine ⟨by rw [hpair 0 0 (by rw [h]; decide), hpair 2 2 (by rw [h]; decide)]; ring,
            by rw [hpair 1 0 (by rw [h]; decide)],
            by rw [hpair 1 1 (by rw [h]; decide)],
            by rw [hpair 1 2 (by rw [h]; decide), hpair 2 2 (by rw [h]; decide)]; ring,
            by rw [hpair 2 1 (by rw [h]; decide)]⟩

/-- Alternating product state `|0202…⟩` proves `hQutritRank5Per` is 1D periodic FF for EVERY even `L ≥ 2`. -/
theorem isFF1DPeriodicQ_hQutritRank5Per_even {L : ℕ} (hL : 2 ≤ L) (heven : L % 2 = 0) :
    IsFF1DPeriodicQ hQutritRank5Per L := by
  let w : Fin L → Fin 3 := fun i => if i.val % 2 = 0 then 0 else 2
  let ψ : QState 3 (Fin L) := fun s => if s = w then 1 else 0
  refine ⟨ψ, fun h0 => by simpa [ψ] using congr_fun h0 w, fun i => ?_⟩
  let i' : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  have hne : i ≠ i' := by
    intro e; have hv := congr_arg Fin.val e; dsimp [i'] at hv
    by_cases hlt : i.val + 1 < L
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : i.val + 1 = L := by omega
      rw [this, Nat.mod_self] at hv; omega
  rw [applyTwoSiteQ_eq_zero_iff hQutritRank5Per hne]
  intro t
  rw [mem_opKerQ_hQutritRank5Per_iff]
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
  have hmod : (w i, w i') = (0, 2) ∨ (w i, w i') = (2, 0) := by
    have hm : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
    rcases hm with h | h
    · left; exact Prod.ext (by simp [w, h]) (by simp [w, i', hstep]; omega)
    · right; exact Prod.ext (by simp [w, h]) (by simp [w, i', hstep]; omega)
  rcases hmod with h | h <;>
    refine ⟨by rw [hpair 0 0 (by rw [h]; decide), hpair 2 2 (by rw [h]; decide)]; ring,
            by rw [hpair 1 0 (by rw [h]; decide)],
            by rw [hpair 1 1 (by rw [h]; decide)],
            by rw [hpair 1 2 (by rw [h]; decide), hpair 2 2 (by rw [h]; decide)]; ring,
            by rw [hpair 2 1 (by rw [h]; decide)]⟩

/-- Explicit 7-term cyclically symmetric ring state certifying 1D periodic FF of `hQutritRank5Per` at `L = 3`. -/
private def r5PerRing3 : QState 3 (Fin 3) := fun s =>
  match s 0, s 1, s 2 with
  | 0, 0, 0 => 1
  | 0, 2, 2 => 1
  | 2, 0, 2 => 1
  | 2, 2, 0 => 1
  | 0, 1, 2 => -1
  | 1, 2, 0 => -1
  | 2, 0, 1 => -1
  | _, _, _ => 0

theorem isFF1DPeriodicQ_hQutritRank5Per_3 : IsFF1DPeriodicQ hQutritRank5Per 3 := by
  refine ⟨r5PerRing3, ?_, fun i => ?_⟩
  · intro h0
    have h1 := congr_fun h0 ![0, 0, 0]
    simp [r5PerRing3] at h1
  · have hc : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x => by fin_cases x <;> simp
    rcases hc i with rfl | rfl | rfl
    · change applyTwoSiteQ hQutritRank5Per 0 1 r5PerRing3 = 0
      rw [applyTwoSiteQ_eq_zero_iff hQutritRank5Per (by decide : (0 : Fin 3) ≠ 1)]
      intro t; rw [mem_opKerQ_hQutritRank5Per_iff]
      rcases hc (t 2) with h | h | h <;> simp [sliceQ, r5PerRing3, setTwoQ, h]
    · change applyTwoSiteQ hQutritRank5Per 1 2 r5PerRing3 = 0
      rw [applyTwoSiteQ_eq_zero_iff hQutritRank5Per (by decide : (1 : Fin 3) ≠ 2)]
      intro t; rw [mem_opKerQ_hQutritRank5Per_iff]
      rcases hc (t 0) with h | h | h <;> simp [sliceQ, r5PerRing3, setTwoQ, h]
    · change applyTwoSiteQ hQutritRank5Per 2 0 r5PerRing3 = 0
      rw [applyTwoSiteQ_eq_zero_iff hQutritRank5Per (by decide : (2 : Fin 3) ≠ 0)]
      intro t; rw [mem_opKerQ_hQutritRank5Per_iff]
      rcases hc (t 1) with h | h | h <;> simp [sliceQ, r5PerRing3, setTwoQ, h]

private def ordR5Per : Fin 3 → ℕ | 0 => 2 | 1 => 1 | 2 => 0

private def r5PerGB_0 : Poly3 := [(1, [0, 0]), (-1, [2, 2])]
private def r5PerGB_1 : Poly3 := [(1, [1, 0])]
private def r5PerGB_2 : Poly3 := [(1, [1, 1])]
private def r5PerGB_3 : Poly3 := [(1, [1, 2]), (1, [2, 2])]
private def r5PerGB_4 : Poly3 := [(1, [2, 1])]
private def r5PerGB_5 : Poly3 := [(1, [0, 2, 2]), (-1, [2, 2, 0])]
private def r5PerGB_6 : Poly3 := [(1, [2, 2, 2])]
private def r5PerGB_7 : Poly3 := [(1, [2, 2, 0, 1])]
private def r5PerGB_8 : Poly3 := [(1, [2, 2, 0, 2])]

private def r5PerGBList : List (ℕ × Poly3) := [
  (2, r5PerGB_0), (2, r5PerGB_1), (2, r5PerGB_2), (2, r5PerGB_3), (2, r5PerGB_4),
  (3, r5PerGB_5), (3, r5PerGB_6), (4, r5PerGB_7), (4, r5PerGB_8)
]

private def r5PerCert_5 : List (ℤ × ℕ × List (Fin 3) × List (Fin 3)) :=
  [(1, 0, [], [0]), (-1, 0, [0], [])]
private lemma r5PerCert_5_ok :
    validComb 3 (r5PerGBList.take 5) r5PerCert_5 = true ∧
    WordTrie.addComb (r5PerGBList.take 5) r5PerCert_5 .empty =
      normPoly (r5PerGB_5.map fun (c, u) => (1 * c, u)) := by decide

private def r5PerCert_6 : List (ℤ × ℕ × List (Fin 3) × List (Fin 3)) :=
  [(-1, 1, [], [0]), (1, 0, [1], []), (1, 3, [], [2])]
private lemma r5PerCert_6_ok :
    validComb 3 (r5PerGBList.take 6) r5PerCert_6 = true ∧
    WordTrie.addComb (r5PerGBList.take 6) r5PerCert_6 .empty =
      normPoly (r5PerGB_6.map fun (c, u) => (1 * c, u)) := by decide

private def r5PerCert_7 : List (ℤ × ℕ × List (Fin 3) × List (Fin 3)) :=
  [(-1, 5, [], [1]), (1, 4, [0, 2], [])]
private lemma r5PerCert_7_ok :
    validComb 4 (r5PerGBList.take 7) r5PerCert_7 = true ∧
    WordTrie.addComb (r5PerGBList.take 7) r5PerCert_7 .empty =
      normPoly (r5PerGB_7.map fun (c, u) => (1 * c, u)) := by decide

private def r5PerCert_8 : List (ℤ × ℕ × List (Fin 3) × List (Fin 3)) :=
  [(-1, 5, [], [2]), (1, 6, [0], [])]
private lemma r5PerCert_8_ok :
    validComb 4 (r5PerGBList.take 8) r5PerCert_8 = true ∧
    WordTrie.addComb (r5PerGBList.take 8) r5PerCert_8 .empty =
      normPoly (r5PerGB_8.map fun (c, u) => (1 * c, u)) := by decide

private def r5PerB : ℕ → List (List (Fin 3))
  | 0 => [[]]
  | 1 => [[0], [1], [2]]
  | 2 => [[0, 1], [0, 2], [2, 0], [2, 2]]
  | 3 => [[0, 2, 0], [2, 0, 1], [2, 0, 2], [2, 2, 0]]
  | 4 => [[0, 2, 0, 1], [0, 2, 0, 2], [2, 0, 2, 0]]
  | 5 => [[0, 2, 0, 2, 0], [2, 0, 2, 0, 1], [2, 0, 2, 0, 2]]
  | _ => []

private lemma r5PerRules_valid :
    (r5PerGBList.map Prod.snd).all (isValidRule ordR5Per) = true := by decide

private lemma r5PerB_steps :
    ∀ k < 5, checkPrefixStep ((r5PerGBList.map Prod.snd).filterMap fun P => P.head?.map Prod.snd)
      (r5PerB k) (r5PerB (k + 1)) = true := by
  intro k hk
  interval_cases k <;> decide

private def r5PerWrapRel0 : List (ℤ × Fin 3 × Fin 3) := [(1, 0, 0), (-1, 2, 2)]
private def r5PerWrapRel1 : List (ℤ × Fin 3 × Fin 3) := [(1, 1, 0)]
private def r5PerWrapRel2 : List (ℤ × Fin 3 × Fin 3) := [(1, 1, 1)]
private def r5PerWrapRel3 : List (ℤ × Fin 3 × Fin 3) := [(1, 1, 2), (1, 2, 2)]
private def r5PerWrapRel4 : List (ℤ × Fin 3 × Fin 3) := [(1, 2, 1)]

private def r5PerWrapRels : List (List (ℤ × Fin 3 × Fin 3)) :=
  [r5PerWrapRel0, r5PerWrapRel1, r5PerWrapRel2, r5PerWrapRel3, r5PerWrapRel4]

private def r5PerDualOpen_0 : List (ℤ × ℕ × List (Fin 3) × List (Fin 3)) :=
  [(1, 5, [2, 2], []), (1, 6, [], [2, 0])]
private def r5PerDualWrap_0 : List (ℤ × ℕ × List (Fin 3)) :=
  [(1, 0, [2, 0, 2])]
private lemma r5PerDual_0_ok :
    validComb 5 r5PerGBList r5PerDualOpen_0 = true ∧
    validWrapComb 5 r5PerWrapRels r5PerDualWrap_0 = true ∧
    WordTrie.addWrapComb r5PerWrapRels r5PerDualWrap_0
      (WordTrie.addComb r5PerGBList r5PerDualOpen_0 .empty) = normPoly [(1, [0, 2, 0, 2, 0])] := by
  decide

private def r5PerDualOpen_1 : List (ℤ × ℕ × List (Fin 3) × List (Fin 3)) :=
  [(-1, 0, [], [2, 0, 0]), (-1, 0, [2, 2, 2], []), (-1, 6, [], [2, 2])]
private def r5PerDualWrap_1 : List (ℤ × ℕ × List (Fin 3)) :=
  [(1, 0, [0, 2, 0]), (1, 3, [0, 2, 0])]
private lemma r5PerDual_1_ok :
    validComb 5 r5PerGBList r5PerDualOpen_1 = true ∧
    validWrapComb 5 r5PerWrapRels r5PerDualWrap_1 = true ∧
    WordTrie.addWrapComb r5PerWrapRels r5PerDualWrap_1
      (WordTrie.addComb r5PerGBList r5PerDualOpen_1 .empty) = normPoly [(1, [2, 0, 2, 0, 1])] := by
  decide

private def r5PerDualOpen_2 : List (ℤ × ℕ × List (Fin 3) × List (Fin 3)) :=
  [(1, 0, [], [2, 0, 0]), (1, 0, [2, 2, 2], []), (1, 6, [], [2, 2])]
private def r5PerDualWrap_2 : List (ℤ × ℕ × List (Fin 3)) :=
  [(-1, 0, [0, 2, 0])]
private lemma r5PerDual_2_ok :
    validComb 5 r5PerGBList r5PerDualOpen_2 = true ∧
    validWrapComb 5 r5PerWrapRels r5PerDualWrap_2 = true ∧
    WordTrie.addWrapComb r5PerWrapRels r5PerDualWrap_2
      (WordTrie.addComb r5PerGBList r5PerDualOpen_2 .empty) = normPoly [(1, [2, 0, 2, 0, 2])] := by
  decide

/-- `hQutritRank5Per` is 1D periodic frustrated at `L = 5`. -/
theorem not_isFF1DPeriodicQ_hQutritRank5Per_5 : ¬ IsFF1DPeriodicQ hQutritRank5Per 5 := by
  rintro ⟨ψ, hψ, hsat⟩
  have hbase : ∀ (p : ℕ) (hp : p + 2 ≤ 5) (s : Fin 5 → Fin 3),
      ψ (patchWord s p [0, 0]) - ψ (patchWord s p [2, 2]) = 0 ∧
      ψ (patchWord s p [1, 0]) = 0 ∧
      ψ (patchWord s p [1, 1]) = 0 ∧
      ψ (patchWord s p [1, 2]) + ψ (patchWord s p [2, 2]) = 0 ∧
      ψ (patchWord s p [2, 1]) = 0 := by
    intro p hp s
    have hsatp := hsat ⟨p, by omega⟩
    have hmod : (⟨(p + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = ⟨p + 1, by omega⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    dsimp only at hsatp
    rw [hmod] at hsatp
    have hne : (⟨p, by omega⟩ : Fin 5) ≠ ⟨p + 1, by omega⟩ := by
      intro e; have := congr_arg Fin.val e; simp at this
    have hker := ((applyTwoSiteQ_eq_zero_iff hQutritRank5Per hne ψ).mp hsatp) s
    rw [mem_opKerQ_hQutritRank5Per_iff] at hker
    simpa only [sliceQ, patchWord_pair_nb s p hp] using hker
  have hp0 : SatisfiesPoly ψ 2 r5PerGB_0 := fun p hp s => by
    have h := (hbase p hp s).1
    simp only [r5PerGB_0, evalPoly, Int.cast_one, Int.cast_neg, one_mul, neg_mul, add_zero]
    linear_combination h
  have hp1 : SatisfiesPoly ψ 2 r5PerGB_1 := fun p hp s => by
    simp only [r5PerGB_1, evalPoly, Int.cast_one, one_mul, add_zero]; exact (hbase p hp s).2.1
  have hp2 : SatisfiesPoly ψ 2 r5PerGB_2 := fun p hp s => by
    simp only [r5PerGB_2, evalPoly, Int.cast_one, one_mul, add_zero]; exact (hbase p hp s).2.2.1
  have hp3 : SatisfiesPoly ψ 2 r5PerGB_3 := fun p hp s => by
    have h := (hbase p hp s).2.2.2.1
    simp only [r5PerGB_3, evalPoly, Int.cast_one, one_mul, add_zero]; linear_combination h
  have hp4 : SatisfiesPoly ψ 2 r5PerGB_4 := fun p hp s => by
    simp only [r5PerGB_4, evalPoly, Int.cast_one, one_mul, add_zero]; exact (hbase p hp s).2.2.2.2
  have hp5 : SatisfiesPoly ψ 3 r5PerGB_5 := by
    refine satisfiesPoly_of_scale_nb ψ 3 r5PerGB_5 1 (by decide) ?_
    refine satisfiesPoly_of_cert ψ 3 (r5PerGBList.take 5) ?_ r5PerCert_5 _ r5PerCert_5_ok.1 r5PerCert_5_ok.2
    intro k d P hk
    have hklt : k < 5 := by
      by_contra hge
      have hlen : (r5PerGBList.take 5).length ≤ k := by simp [r5PerGBList]; omega
      rw [List.getElem?_eq_none hlen] at hk; cases hk
    interval_cases k <;> simp only [r5PerGBList, List.take, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hk <;> rcases hk with ⟨rfl, rfl⟩
    · exact hp0
    · exact hp1
    · exact hp2
    · exact hp3
    · exact hp4
  have hp6 : SatisfiesPoly ψ 3 r5PerGB_6 := by
    refine satisfiesPoly_of_scale_nb ψ 3 r5PerGB_6 1 (by decide) ?_
    refine satisfiesPoly_of_cert ψ 3 (r5PerGBList.take 6) ?_ r5PerCert_6 _ r5PerCert_6_ok.1 r5PerCert_6_ok.2
    intro k d P hk
    have hklt : k < 6 := by
      by_contra hge
      have hlen : (r5PerGBList.take 6).length ≤ k := by simp [r5PerGBList]; omega
      rw [List.getElem?_eq_none hlen] at hk; cases hk
    interval_cases k <;> simp only [r5PerGBList, List.take, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hk <;> rcases hk with ⟨rfl, rfl⟩
    · exact hp0
    · exact hp1
    · exact hp2
    · exact hp3
    · exact hp4
    · exact hp5
  have hp7 : SatisfiesPoly ψ 4 r5PerGB_7 := by
    refine satisfiesPoly_of_scale_nb ψ 4 r5PerGB_7 1 (by decide) ?_
    refine satisfiesPoly_of_cert ψ 4 (r5PerGBList.take 7) ?_ r5PerCert_7 _ r5PerCert_7_ok.1 r5PerCert_7_ok.2
    intro k d P hk
    have hklt : k < 7 := by
      by_contra hge
      have hlen : (r5PerGBList.take 7).length ≤ k := by simp [r5PerGBList]; omega
      rw [List.getElem?_eq_none hlen] at hk; cases hk
    interval_cases k <;> simp only [r5PerGBList, List.take, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hk <;> rcases hk with ⟨rfl, rfl⟩
    · exact hp0
    · exact hp1
    · exact hp2
    · exact hp3
    · exact hp4
    · exact hp5
    · exact hp6
  have hp8 : SatisfiesPoly ψ 4 r5PerGB_8 := by
    refine satisfiesPoly_of_scale_nb ψ 4 r5PerGB_8 1 (by decide) ?_
    refine satisfiesPoly_of_cert ψ 4 (r5PerGBList.take 8) ?_ r5PerCert_8 _ r5PerCert_8_ok.1 r5PerCert_8_ok.2
    intro k d P hk
    have hklt : k < 8 := by
      by_contra hge
      have hlen : (r5PerGBList.take 8).length ≤ k := by simp [r5PerGBList]; omega
      rw [List.getElem?_eq_none hlen] at hk; cases hk
    interval_cases k <;> simp only [r5PerGBList, List.take, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hk <;> rcases hk with ⟨rfl, rfl⟩
    · exact hp0
    · exact hp1
    · exact hp2
    · exact hp3
    · exact hp4
    · exact hp5
    · exact hp6
    · exact hp7
  have htab_all : ∀ (idx d : ℕ) (P : Poly3), r5PerGBList[idx]? = some (d, P) → SatisfiesPoly ψ d P := by
    intro k d P hk
    have hklt : k < 9 := by
      by_contra hge
      have hlen : r5PerGBList.length ≤ k := by simp [r5PerGBList]; omega
      rw [List.getElem?_eq_none hlen] at hk; cases hk
    interval_cases k <;> simp only [r5PerGBList, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at hk <;> rcases hk with ⟨rfl, rfl⟩
    · exact hp0
    · exact hp1
    · exact hp2
    · exact hp3
    · exact hp4
    · exact hp5
    · exact hp6
    · exact hp7
    · exact hp8
  have hwrap_all : ∀ (ridx : ℕ) (rel : List (ℤ × Fin 3 × Fin 3)), r5PerWrapRels[ridx]? = some rel →
      ∀ t : Fin 5 → Fin 3,
        (rel.map fun (rc, a, b) =>
          (rc : ℂ) * ψ (setTwoQ t ⟨4, by omega⟩ ⟨0, by omega⟩ a b)).sum = 0 := by
    intro ridx rel hrel t
    have hsat4 := hsat ⟨4, by omega⟩
    have hne4 : (⟨4, by omega⟩ : Fin 5) ≠ ⟨0, by omega⟩ := by decide
    have hmod4 : (⟨(4 + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = ⟨0, by omega⟩ := by decide
    dsimp only at hsat4
    rw [hmod4] at hsat4
    have hker := ((applyTwoSiteQ_eq_zero_iff hQutritRank5Per hne4 ψ).mp hsat4) t
    rw [mem_opKerQ_hQutritRank5Per_iff] at hker
    simp only [sliceQ] at hker
    have hrlt : ridx < 5 := by
      by_contra hge
      have hlen : r5PerWrapRels.length ≤ ridx := by simp [r5PerWrapRels]; omega
      rw [List.getElem?_eq_none hlen] at hrel; cases hrel
    interval_cases ridx <;> simp only [r5PerWrapRels, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hrel <;> subst hrel
    · simp only [r5PerWrapRel0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Int.cast_one, Int.cast_neg, one_mul, neg_mul, add_zero]
      linear_combination hker.1
    · simp only [r5PerWrapRel1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Int.cast_one, one_mul, add_zero]
      exact hker.2.1
    · simp only [r5PerWrapRel2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Int.cast_one, one_mul, add_zero]
      exact hker.2.2.1
    · simp only [r5PerWrapRel3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Int.cast_one, one_mul, add_zero]
      linear_combination hker.2.2.2.1
    · simp only [r5PerWrapRel4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Int.cast_one, one_mul, add_zero]
      exact hker.2.2.2.2
  apply hψ
  refine state_eq_zero_of_gb_and_basis ordR5Per ψ (r5PerGBList.map Prod.snd) ?_ ?_ r5PerB
    (by decide) r5PerB_steps ?_
  · intro P hP; exact List.all_eq_true.mp r5PerRules_valid P hP
  · intro P hP
    simp only [r5PerGBList, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hp0
    · exact hp1
    · exact hp2
    · exact hp3
    · exact hp4
    · exact hp5
    · exact hp6
    · exact hp7
    · exact hp8
  · intro w hw
    simp only [r5PerB, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact vanish_word_of_wrap_cert (by omega) ψ r5PerGBList htab_all r5PerWrapRels hwrap_all
        r5PerDualOpen_0 r5PerDualWrap_0 1 [0, 2, 0, 2, 0] (by decide) (by decide)
        r5PerDual_0_ok.1 r5PerDual_0_ok.2.1 r5PerDual_0_ok.2.2
    · exact vanish_word_of_wrap_cert (by omega) ψ r5PerGBList htab_all r5PerWrapRels hwrap_all
        r5PerDualOpen_1 r5PerDualWrap_1 1 [2, 0, 2, 0, 1] (by decide) (by decide)
        r5PerDual_1_ok.1 r5PerDual_1_ok.2.1 r5PerDual_1_ok.2.2
    · exact vanish_word_of_wrap_cert (by omega) ψ r5PerGBList htab_all r5PerWrapRels hwrap_all
        r5PerDualOpen_2 r5PerDualWrap_2 1 [2, 0, 2, 0, 2] (by decide) (by decide)
        r5PerDual_2_ok.1 r5PerDual_2_ok.2.1 r5PerDual_2_ok.2.2

/-- **Theorem (Qutrit Rank-5 1D Periodic Cutoff Lower Bound `≥ 5` & Open-vs-Periodic Separation)**:
    There exists a rank-5 PSD two-qutrit interaction `h` that is frustration-free on EVERY 1D open
    chain `L ≥ 0` and on EVERY periodic ring `2 ≤ L ≤ 4`, yet frustrated on the ring `L = 5`. -/
theorem qutrit_rank_five_1d_periodic_lower_5 :
    ∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (rowSpaceQ h) = 5 ∧
      (∀ L : ℕ, IsFF1DOpenQ h L) ∧
      (∀ L : ℕ, 2 ≤ L → L ≤ 4 → IsFF1DPeriodicQ h L) ∧
      ¬ IsFF1DPeriodicQ h 5 := by
  refine ⟨hQutritRank5Per, hQutritRank5Per_posSemidef, finrank_rowSpaceQ_hQutritRank5Per,
    isFF1DOpenQ_hQutritRank5Per_all, ?_, not_isFF1DPeriodicQ_hQutritRank5Per_5⟩
  intro L h2 h4
  interval_cases L
  · exact isFF1DPeriodicQ_hQutritRank5Per_even (by omega) (by decide)
  · exact isFF1DPeriodicQ_hQutritRank5Per_3
  · exact isFF1DPeriodicQ_hQutritRank5Per_even (by omega) (by decide)

/-- **Corollary (Qutrit Rank-5 2D Periodic Cutoff Lower Bound `≥ 5`)**. -/
theorem qutrit_rank_five_2d_periodic_lower_5 :
    ∃ hH hV : TwoQuditOp 3, hH.PosSemidef ∧ hV.PosSemidef ∧
      Module.finrank ℂ (rowSpaceQ hH) = 5 ∧
      (∀ L : ℕ, 2 ≤ L → L ≤ 4 → IsFF2DPeriodicQ hH hV L) ∧
      ¬ IsFF2DPeriodicQ hH hV 5 := by
  obtain ⟨h, hpsd, hrk, _, hff, hfr⟩ := qutrit_rank_five_1d_periodic_lower_5
  exact ⟨h, 0, hpsd, Matrix.PosSemidef.zero, hrk,
    fun L h2 h4 => (isFF2DPeriodicQ_zeroV_iff h h2).mpr (hff L h2 h4),
    fun h2d => hfr ((isFF2DPeriodicQ_zeroV_iff h (by omega)).mp h2d)⟩


/-! ### Part 4: Qutrit Rank-4 (`dim K = 5`) 1D & 2D Open Lower Bound `≥ 8` -/

/-- Four 7-nonzero `{-1, 0, 1}` relation vectors defining `hQutritRank4Open`:
    `xx = 0`, `xy + yy - zy = 0`, `yz = 0`, `zx + zz = 0`. -/
def rQutritRank4Open : Fin 4 → TwoQudit 3
  | 0 => fun p => if p = (0, 0) then 1 else 0
  | 1 => fun p => if p = (0, 1) ∨ p = (1, 1) then 1 else if p = (2, 1) then -1 else 0
  | 2 => fun p => if p = (1, 2) then 1 else 0
  | 3 => fun p => if p = (2, 0) ∨ p = (2, 2) then 1 else 0

/-- Explicit rank-4 PSD two-qutrit interaction achieving 1D open cutoff lower bound `≥ 8`. -/
def hQutritRank4Open : TwoQuditOp 3 := sumRankOneOpQ rQutritRank4Open

lemma hQutritRank4Open_posSemidef : hQutritRank4Open.PosSemidef :=
  posSemidef_sumRankOneOpQ rQutritRank4Open

lemma mem_opKerQ_hQutritRank4Open_iff (v : TwoQudit 3) :
    v ∈ opKerQ hQutritRank4Open ↔
      v (0, 0) = 0 ∧
      v (1, 1) + v (0, 1) - v (2, 1) = 0 ∧
      v (1, 2) = 0 ∧
      v (2, 2) + v (2, 0) = 0 := by
  rw [hQutritRank4Open, mem_opKerQ_sumRankOneOpQ_iff]
  have h0 : star (rQutritRank4Open 0) ⬝ᵥ v = v (0, 0) := by
    simp [dotProduct, rQutritRank4Open]
  have h1 : star (rQutritRank4Open 1) ⬝ᵥ v = v (1, 1) + v (0, 1) - v (2, 1) := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, rQutritRank4Open]; ring
  have h2 : star (rQutritRank4Open 2) ⬝ᵥ v = v (1, 2) := by
    simp [dotProduct, rQutritRank4Open]
  have h3 : star (rQutritRank4Open 3) ⬝ᵥ v = v (2, 2) + v (2, 0) := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, rQutritRank4Open]; ring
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

lemma finrank_rowSpaceQ_hQutritRank4Open : Module.finrank ℂ (rowSpaceQ hQutritRank4Open) = 4 := by
  let e : opKerQ hQutritRank4Open ≃ₗ[ℂ] (Fin 5 → ℂ) :=
    { toFun := fun v => ![v.val (0, 1), v.val (0, 2), v.val (1, 0), v.val (1, 1), v.val (2, 0)]
      invFun := fun c =>
        ⟨fun p =>
          if p = (0, 1) then c 0
          else if p = (0, 2) then c 1
          else if p = (1, 0) then c 2
          else if p = (1, 1) then c 3
          else if p = (2, 0) then c 4
          else if p = (2, 1) then c 0 + c 3
          else if p = (2, 2) then -c 4
          else 0,
         (mem_opKerQ_hQutritRank4Open_iff _).mpr (by simp; ring)⟩
      left_inv := fun v => by
        obtain ⟨e0, e1, e2, e3⟩ := (mem_opKerQ_hQutritRank4Open_iff v.val).mp v.2
        apply Subtype.ext; ext ⟨a, b⟩
        have h21 : v.val (2, 1) = v.val (0, 1) + v.val (1, 1) := by linear_combination -e1
        have h22 : v.val (2, 2) = -v.val (2, 0) := eq_neg_of_add_eq_zero_left e3
        fin_cases a <;> fin_cases b <;> simp [e0, e2, h21, h22]
      right_inv := fun c => by ext i; fin_cases i <;> simp
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
  have hker : Module.finrank ℂ (opKerQ hQutritRank4Open) = 5 := by
    rw [e.finrank_eq]; simp
  have h1 := finrank_opKerQ_add_rowSpaceQ hQutritRank4Open
  omega

private def r4OpenDims : Fin 8 → ℕ := ![1, 3, 5, 6, 6, 5, 3, 1]

private def r4OpenMData : Fin 7 → Fin 3 → List (List ℤ)
  | ⟨0, _⟩, ⟨0, _⟩ => [[1, 0, 0]]
  | ⟨0, _⟩, ⟨1, _⟩ => [[0, 1, 0]]
  | ⟨0, _⟩, ⟨2, _⟩ => [[0, 0, 1]]
  | ⟨1, _⟩, ⟨0, _⟩ => [[0, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 0, 0, -1]]
  | ⟨1, _⟩, ⟨1, _⟩ => [[0, 0, -1, 1, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]]
  | ⟨1, _⟩, ⟨2, _⟩ => [[1, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 1]]
  | ⟨2, _⟩, ⟨0, _⟩ => [[-1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0]]
  | ⟨2, _⟩, ⟨1, _⟩ => [[0, 0, 0, -1, 0, 2], [0, 0, 0, -1, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 1]]
  | ⟨2, _⟩, ⟨2, _⟩ => [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]]
  | ⟨3, _⟩, ⟨0, _⟩ => [[0, 0, 0, 0, 0, 0], [-2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 2]]
  | ⟨3, _⟩, ⟨1, _⟩ => [[0, 0, 0, -1, 0, 0], [0, 0, 0, -2, 0, 0], [0, 0, 0, -2, 0, 0], [0, 0, 0, 2, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]]
  | ⟨3, _⟩, ⟨2, _⟩ => [[0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0], [0, 0, 0, 0, 0, 0]]
  | ⟨4, _⟩, ⟨0, _⟩ => [[0, 0, 0, 0, 0], [-1, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, -1, 0], [0, 0, 0, 0, 0]]
  | ⟨4, _⟩, ⟨1, _⟩ => [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]]
  | ⟨4, _⟩, ⟨2, _⟩ => [[0, 0, 0, 0, 0], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]
  | ⟨5, _⟩, ⟨0, _⟩ => [[0, 0, 0], [-1, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, -1]]
  | ⟨5, _⟩, ⟨1, _⟩ => [[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0]]
  | ⟨5, _⟩, ⟨2, _⟩ => [[0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 0], [0, 0, 1]]
  | ⟨6, _⟩, ⟨0, _⟩ => [[0], [-1], [0]]
  | ⟨6, _⟩, ⟨1, _⟩ => [[0], [0], [0]]
  | ⟨6, _⟩, ⟨2, _⟩ => [[0], [1], [0]]

private def r4OpenM (k : Fin 7) (c : Fin 3) :
    Fin (r4OpenDims k.castSucc) → Fin (r4OpenDims k.succ) → ℤ :=
  matOfListNB (r4OpenMData k c)

private def r4OpenE0 : Fin (r4OpenDims 0) → ℤ := fun _ => 1
private def r4OpenTau : Fin (r4OpenDims (Fin.last 7)) → ℤ := fun _ => 1

private def r4OpenRel0 : List (ℤ × Fin 3 × Fin 3) := [(1, 0, 0)]
private def r4OpenRel1 : List (ℤ × Fin 3 × Fin 3) := [(1, 1, 1), (1, 0, 1), (-1, 2, 1)]
private def r4OpenRel2 : List (ℤ × Fin 3 × Fin 3) := [(1, 1, 2)]
private def r4OpenRel3 : List (ℤ × Fin 3 × Fin 3) := [(1, 2, 2), (1, 2, 0)]

private lemma r4Open_bond_0 :
    (∀ r c, evalRelList (fun a b => matMul (r4OpenM ⟨0, by decide⟩ a) (r4OpenM ⟨1, by decide⟩ b) r c) r4OpenRel0 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r4OpenM ⟨0, by decide⟩ a) (r4OpenM ⟨1, by decide⟩ b) r c) r4OpenRel1 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r4OpenM ⟨0, by decide⟩ a) (r4OpenM ⟨1, by decide⟩ b) r c) r4OpenRel2 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r4OpenM ⟨0, by decide⟩ a) (r4OpenM ⟨1, by decide⟩ b) r c) r4OpenRel3 = 0) := by
  decide

private lemma r4Open_bond_1 :
    (∀ r c, evalRelList (fun a b => matMul (r4OpenM ⟨1, by decide⟩ a) (r4OpenM ⟨2, by decide⟩ b) r c) r4OpenRel0 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r4OpenM ⟨1, by decide⟩ a) (r4OpenM ⟨2, by decide⟩ b) r c) r4OpenRel1 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r4OpenM ⟨1, by decide⟩ a) (r4OpenM ⟨2, by decide⟩ b) r c) r4OpenRel2 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r4OpenM ⟨1, by decide⟩ a) (r4OpenM ⟨2, by decide⟩ b) r c) r4OpenRel3 = 0) := by
  decide

private lemma r4Open_bond_2 :
    (∀ r c, evalRelList (fun a b => matMul (r4OpenM ⟨2, by decide⟩ a) (r4OpenM ⟨3, by decide⟩ b) r c) r4OpenRel0 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r4OpenM ⟨2, by decide⟩ a) (r4OpenM ⟨3, by decide⟩ b) r c) r4OpenRel1 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r4OpenM ⟨2, by decide⟩ a) (r4OpenM ⟨3, by decide⟩ b) r c) r4OpenRel2 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r4OpenM ⟨2, by decide⟩ a) (r4OpenM ⟨3, by decide⟩ b) r c) r4OpenRel3 = 0) := by
  decide

private lemma r4Open_bond_3 :
    (∀ r c, evalRelList (fun a b => matMul (r4OpenM ⟨3, by decide⟩ a) (r4OpenM ⟨4, by decide⟩ b) r c) r4OpenRel0 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r4OpenM ⟨3, by decide⟩ a) (r4OpenM ⟨4, by decide⟩ b) r c) r4OpenRel1 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r4OpenM ⟨3, by decide⟩ a) (r4OpenM ⟨4, by decide⟩ b) r c) r4OpenRel2 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r4OpenM ⟨3, by decide⟩ a) (r4OpenM ⟨4, by decide⟩ b) r c) r4OpenRel3 = 0) := by
  decide

private lemma r4Open_bond_4 :
    (∀ r c, evalRelList (fun a b => matMul (r4OpenM ⟨4, by decide⟩ a) (r4OpenM ⟨5, by decide⟩ b) r c) r4OpenRel0 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r4OpenM ⟨4, by decide⟩ a) (r4OpenM ⟨5, by decide⟩ b) r c) r4OpenRel1 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r4OpenM ⟨4, by decide⟩ a) (r4OpenM ⟨5, by decide⟩ b) r c) r4OpenRel2 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r4OpenM ⟨4, by decide⟩ a) (r4OpenM ⟨5, by decide⟩ b) r c) r4OpenRel3 = 0) := by
  decide

private lemma r4Open_bond_5 :
    (∀ r c, evalRelList (fun a b => matMul (r4OpenM ⟨5, by decide⟩ a) (r4OpenM ⟨6, by decide⟩ b) r c) r4OpenRel0 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r4OpenM ⟨5, by decide⟩ a) (r4OpenM ⟨6, by decide⟩ b) r c) r4OpenRel1 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r4OpenM ⟨5, by decide⟩ a) (r4OpenM ⟨6, by decide⟩ b) r c) r4OpenRel2 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r4OpenM ⟨5, by decide⟩ a) (r4OpenM ⟨6, by decide⟩ b) r c) r4OpenRel3 = 0) := by
  decide

private lemma r4Open_bond_all (i : Fin 7) (hi : i.val + 1 < 7) :
    (∀ r c, evalRelList (fun a b => matMul (r4OpenM i a) (r4OpenM ⟨i.val + 1, hi⟩ b) r c) r4OpenRel0 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r4OpenM i a) (r4OpenM ⟨i.val + 1, hi⟩ b) r c) r4OpenRel1 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r4OpenM i a) (r4OpenM ⟨i.val + 1, hi⟩ b) r c) r4OpenRel2 = 0) ∧
    (∀ r c, evalRelList (fun a b => matMul (r4OpenM i a) (r4OpenM ⟨i.val + 1, hi⟩ b) r c) r4OpenRel3 = 0) := by
  rcases i with ⟨iv, hiv⟩
  dsimp only at hi
  have hiv6 : iv < 6 := by omega
  interval_cases iv
  · exact r4Open_bond_0
  · exact r4Open_bond_1
  · exact r4Open_bond_2
  · exact r4Open_bond_3
  · exact r4Open_bond_4
  · exact r4Open_bond_5

private lemma r4Open_w7_ne_zero :
    evalGradedFast r4OpenDims r4OpenM r4OpenE0 r4OpenTau (listToFin3 7 [1, 1, 1, 1, 0, 2, 2]) ≠ 0 := by
  decide

/-- `hQutritRank4Open` is 1D open frustration-free at `L = 7`. -/
theorem isFF1DOpenQ_hQutritRank4Open_7 : IsFF1DOpenQ hQutritRank4Open 7 := by
  let ψ : QState 3 (Fin 7) := fun s => ((evalGraded r4OpenDims r4OpenM r4OpenE0 r4OpenTau s : ℤ) : ℂ)
  refine ⟨ψ, ?_, ?_⟩
  · intro h0
    have hval := congr_fun h0 (listToFin3 7 [1, 1, 1, 1, 0, 2, 2])
    exact r4Open_w7_ne_zero (by rw [evalGradedFast_eq]; exact Int.cast_eq_zero.mp hval)
  · intro i hi
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    rw [applyTwoSiteQ_eq_zero_iff hQutritRank4Open hne]
    intro t
    rw [mem_opKerQ_hQutritRank4Open_iff]
    have hb := r4Open_bond_all i hi
    have hz0 := evalGraded_bond_rel_zero r4OpenDims r4OpenM r4OpenE0 r4OpenTau i hi r4OpenRel0 hb.1 t
    have hz1 := evalGraded_bond_rel_zero r4OpenDims r4OpenM r4OpenE0 r4OpenTau i hi r4OpenRel1 hb.2.1 t
    have hz2 := evalGraded_bond_rel_zero r4OpenDims r4OpenM r4OpenE0 r4OpenTau i hi r4OpenRel2 hb.2.2.1 t
    have hz3 := evalGraded_bond_rel_zero r4OpenDims r4OpenM r4OpenE0 r4OpenTau i hi r4OpenRel3 hb.2.2.2 t
    simp only [r4OpenRel0, r4OpenRel1, r4OpenRel2, r4OpenRel3,
      evalRelList, one_mul, neg_mul, add_zero] at hz0 hz1 hz2 hz3
    simp only [sliceQ, ψ]
    exact ⟨Int.cast_eq_zero.mpr hz0, int_rel_add_sub_zero _ _ _ hz1,
      Int.cast_eq_zero.mpr hz2, int_rel_add_zero _ _ hz3⟩

private def ordR4Open : Fin 3 → ℕ | 0 => 0 | 1 => 2 | 2 => 1

private def r4OpenGB_0 : Poly3 := [(1, [0, 0])]
private def r4OpenGB_1 : Poly3 := [(1, [1, 1]), (-1, [2, 1]), (1, [0, 1])]
private def r4OpenGB_2 : Poly3 := [(1, [1, 2])]
private def r4OpenGB_3 : Poly3 := [(1, [2, 2]), (1, [2, 0])]
private def r4OpenGB_4 : Poly3 := [(1, [1, 0, 1]), (-2, [2, 0, 1]), (-1, [0, 2, 1])]
private def r4OpenGB_5 : Poly3 := [(1, [2, 0, 2])]
private def r4OpenGB_6 : Poly3 := [(1, [1, 0, 2, 1]), (2, [0, 2, 0, 1])]
private def r4OpenGB_7 : Poly3 := [(1, [1, 0, 2, 0, 1])]

private def r4OpenGBList : List (ℕ × Poly3) := [
  (2, r4OpenGB_0), (2, r4OpenGB_1), (2, r4OpenGB_2), (2, r4OpenGB_3),
  (3, r4OpenGB_4), (3, r4OpenGB_5), (4, r4OpenGB_6), (5, r4OpenGB_7)
]

private def r4OpenCert_4 : List (ℤ × ℕ × List (Fin 3) × List (Fin 3)) :=
  [(-1, 1, [], [1]), (1, 1, [1], []), (1, 2, [], [1]), (-1, 1, [2], []),
   (-1, 3, [], [1]), (1, 1, [0], []), (-1, 0, [], [1])]
private lemma r4OpenCert_4_ok :
    validComb 3 (r4OpenGBList.take 4) r4OpenCert_4 = true ∧
    WordTrie.addComb (r4OpenGBList.take 4) r4OpenCert_4 .empty =
      normPoly (r4OpenGB_4.map fun (c, u) => (1 * c, u)) := by decide

private def r4OpenCert_5 : List (ℤ × ℕ × List (Fin 3) × List (Fin 3)) :=
  [(1, 3, [], [2]), (-1, 3, [2], []), (1, 3, [], [0]), (-1, 0, [2], [])]
private lemma r4OpenCert_5_ok :
    validComb 3 (r4OpenGBList.take 5) r4OpenCert_5 = true ∧
    WordTrie.addComb (r4OpenGBList.take 5) r4OpenCert_5 .empty =
      normPoly (r4OpenGB_5.map fun (c, u) => (1 * c, u)) := by decide

private def r4OpenCert_6 : List (ℤ × ℕ × List (Fin 3) × List (Fin 3)) :=
  [(1, 1, [], [0, 1]), (-1, 4, [1], []), (-2, 2, [], [0, 1]), (1, 4, [2], []),
   (2, 3, [], [0, 1]), (1, 5, [], [1]), (-2, 0, [2], [1]), (-1, 4, [0], []), (-1, 0, [], [2, 1])]
private lemma r4OpenCert_6_ok :
    validComb 4 (r4OpenGBList.take 6) r4OpenCert_6 = true ∧
    WordTrie.addComb (r4OpenGBList.take 6) r4OpenCert_6 .empty =
      normPoly (r4OpenGB_6.map fun (c, u) => (1 * c, u)) := by decide

private def r4OpenCert_7 : List (ℤ × ℕ × List (Fin 3) × List (Fin 3)) :=
  [(-1, 1, [], [0, 2, 1]), (1, 6, [1], []), (-1, 6, [2], []),
   (2, 5, [], [0, 1]), (1, 6, [0], []), (-2, 0, [], [2, 0, 1])]
private lemma r4OpenCert_7_ok :
    validComb 5 (r4OpenGBList.take 7) r4OpenCert_7 = true ∧
    WordTrie.addComb (r4OpenGBList.take 7) r4OpenCert_7 .empty =
      normPoly (r4OpenGB_7.map fun (c, u) => (2 * c, u)) := by decide

private def r4OpenB : ℕ → List (List (Fin 3))
  | 0 => [[]]
  | 1 => [[0], [1], [2]]
  | 2 => [[0, 1], [0, 2], [1, 0], [2, 0], [2, 1]]
  | 3 => [[0, 1, 0], [0, 2, 0], [0, 2, 1], [1, 0, 2], [2, 0, 1], [2, 1, 0]]
  | 4 => [[0, 1, 0, 2], [0, 2, 0, 1], [0, 2, 1, 0], [1, 0, 2, 0], [2, 0, 1, 0], [2, 1, 0, 2]]
  | 5 => [[0, 1, 0, 2, 0], [0, 2, 0, 1, 0], [0, 2, 1, 0, 2], [2, 0, 1, 0, 2], [2, 1, 0, 2, 0]]
  | 6 => [[0, 2, 0, 1, 0, 2], [0, 2, 1, 0, 2, 0], [2, 0, 1, 0, 2, 0]]
  | 7 => [[0, 2, 0, 1, 0, 2, 0]]
  | _ => []

private lemma r4OpenRules_valid :
    (r4OpenGBList.map Prod.snd).all (isValidRule ordR4Open) = true := by decide

private lemma r4OpenB_steps :
    ∀ k < 8, checkPrefixStep ((r4OpenGBList.map Prod.snd).filterMap fun P => P.head?.map Prod.snd)
      (r4OpenB k) (r4OpenB (k + 1)) = true := by
  intro k hk
  interval_cases k <;> decide

/-- `hQutritRank4Open` is 1D open frustrated at `L = 8`. -/
theorem not_isFF1DOpenQ_hQutritRank4Open_8 : ¬ IsFF1DOpenQ hQutritRank4Open 8 := by
  rintro ⟨ψ, hψ, hsat⟩
  have hbase : ∀ (p : ℕ) (hp : p + 2 ≤ 8) (s : Fin 8 → Fin 3),
      ψ (patchWord s p [0, 0]) = 0 ∧
      ψ (patchWord s p [1, 1]) + ψ (patchWord s p [0, 1]) - ψ (patchWord s p [2, 1]) = 0 ∧
      ψ (patchWord s p [1, 2]) = 0 ∧
      ψ (patchWord s p [2, 2]) + ψ (patchWord s p [2, 0]) = 0 := by
    intro p hp s
    have hne : (⟨p, by omega⟩ : Fin 8) ≠ ⟨p + 1, by omega⟩ := by
      intro e; have := congr_arg Fin.val e; simp at this
    have hker := ((applyTwoSiteQ_eq_zero_iff hQutritRank4Open hne ψ).mp
      (hsat ⟨p, by omega⟩ (by dsimp; omega))) s
    rw [mem_opKerQ_hQutritRank4Open_iff] at hker
    simpa only [sliceQ, patchWord_pair_nb s p hp] using hker
  have hg0 : SatisfiesPoly ψ 2 r4OpenGB_0 := fun p hp s => by
    simp only [r4OpenGB_0, evalPoly, Int.cast_one, one_mul, add_zero]; exact (hbase p hp s).1
  have hg1 : SatisfiesPoly ψ 2 r4OpenGB_1 := fun p hp s => by
    have h := (hbase p hp s).2.1
    simp only [r4OpenGB_1, evalPoly, Int.cast_one, Int.cast_neg, one_mul, neg_mul, add_zero]
    linear_combination h
  have hg2 : SatisfiesPoly ψ 2 r4OpenGB_2 := fun p hp s => by
    simp only [r4OpenGB_2, evalPoly, Int.cast_one, one_mul, add_zero]; exact (hbase p hp s).2.2.1
  have hg3 : SatisfiesPoly ψ 2 r4OpenGB_3 := fun p hp s => by
    have h := (hbase p hp s).2.2.2
    simp only [r4OpenGB_3, evalPoly, Int.cast_one, one_mul, add_zero]; linear_combination h
  have hg4 : SatisfiesPoly ψ 3 r4OpenGB_4 := by
    refine satisfiesPoly_of_scale_nb ψ 3 r4OpenGB_4 1 (by decide) ?_
    refine satisfiesPoly_of_cert ψ 3 (r4OpenGBList.take 4) ?_ r4OpenCert_4 _ r4OpenCert_4_ok.1 r4OpenCert_4_ok.2
    intro k d P hk
    have hklt : k < 4 := by
      by_contra hge
      have hlen : (r4OpenGBList.take 4).length ≤ k := by simp [r4OpenGBList]; omega
      rw [List.getElem?_eq_none hlen] at hk; cases hk
    interval_cases k <;> simp only [r4OpenGBList, List.take, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hk <;> rcases hk with ⟨rfl, rfl⟩
    · exact hg0
    · exact hg1
    · exact hg2
    · exact hg3
  have hg5 : SatisfiesPoly ψ 3 r4OpenGB_5 := by
    refine satisfiesPoly_of_scale_nb ψ 3 r4OpenGB_5 1 (by decide) ?_
    refine satisfiesPoly_of_cert ψ 3 (r4OpenGBList.take 5) ?_ r4OpenCert_5 _ r4OpenCert_5_ok.1 r4OpenCert_5_ok.2
    intro k d P hk
    have hklt : k < 5 := by
      by_contra hge
      have hlen : (r4OpenGBList.take 5).length ≤ k := by simp [r4OpenGBList]; omega
      rw [List.getElem?_eq_none hlen] at hk; cases hk
    interval_cases k <;> simp only [r4OpenGBList, List.take, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hk <;> rcases hk with ⟨rfl, rfl⟩
    · exact hg0
    · exact hg1
    · exact hg2
    · exact hg3
    · exact hg4
  have hg6 : SatisfiesPoly ψ 4 r4OpenGB_6 := by
    refine satisfiesPoly_of_scale_nb ψ 4 r4OpenGB_6 1 (by decide) ?_
    refine satisfiesPoly_of_cert ψ 4 (r4OpenGBList.take 6) ?_ r4OpenCert_6 _ r4OpenCert_6_ok.1 r4OpenCert_6_ok.2
    intro k d P hk
    have hklt : k < 6 := by
      by_contra hge
      have hlen : (r4OpenGBList.take 6).length ≤ k := by simp [r4OpenGBList]; omega
      rw [List.getElem?_eq_none hlen] at hk; cases hk
    interval_cases k <;> simp only [r4OpenGBList, List.take, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hk <;> rcases hk with ⟨rfl, rfl⟩
    · exact hg0
    · exact hg1
    · exact hg2
    · exact hg3
    · exact hg4
    · exact hg5
  have hg7 : SatisfiesPoly ψ 5 r4OpenGB_7 := by
    refine satisfiesPoly_of_scale_nb ψ 5 r4OpenGB_7 2 (by decide) ?_
    refine satisfiesPoly_of_cert ψ 5 (r4OpenGBList.take 7) ?_ r4OpenCert_7 _ r4OpenCert_7_ok.1 r4OpenCert_7_ok.2
    intro k d P hk
    have hklt : k < 7 := by
      by_contra hge
      have hlen : (r4OpenGBList.take 7).length ≤ k := by simp [r4OpenGBList]; omega
      rw [List.getElem?_eq_none hlen] at hk; cases hk
    interval_cases k <;> simp only [r4OpenGBList, List.take, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hk <;> rcases hk with ⟨rfl, rfl⟩
    · exact hg0
    · exact hg1
    · exact hg2
    · exact hg3
    · exact hg4
    · exact hg5
    · exact hg6
  apply hψ
  refine state_eq_zero_of_gb_and_basis ordR4Open ψ (r4OpenGBList.map Prod.snd) ?_ ?_ r4OpenB
    (by decide) r4OpenB_steps ?_
  · intro P hP; exact List.all_eq_true.mp r4OpenRules_valid P hP
  · intro P hP
    simp only [r4OpenGBList, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hg0
    · exact hg1
    · exact hg2
    · exact hg3
    · exact hg4
    · exact hg5
    · exact hg6
    · exact hg7
  · intro w hw; simp [r4OpenB] at hw

/-- **Theorem (Qutrit Rank-4 1D Open Cutoff Lower Bound `≥ 8`)**. -/
theorem qutrit_rank_four_1d_open_lower_8 :
    ∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (rowSpaceQ h) = 4 ∧
      IsFF1DOpenQ h 7 ∧ ¬ IsFF1DOpenQ h 8 :=
  ⟨hQutritRank4Open, hQutritRank4Open_posSemidef, finrank_rowSpaceQ_hQutritRank4Open,
    isFF1DOpenQ_hQutritRank4Open_7, not_isFF1DOpenQ_hQutritRank4Open_8⟩

/-- **Corollary (Qutrit Rank-4 2D Open Cutoff Lower Bound `≥ 8`)**. -/
theorem qutrit_rank_four_2d_open_lower_8 :
    ∃ hH hV : TwoQuditOp 3, hH.PosSemidef ∧ hV.PosSemidef ∧
      Module.finrank ℂ (rowSpaceQ hH) = 4 ∧
      IsFF2DOpenQ hH hV 7 ∧ ¬ IsFF2DOpenQ hH hV 8 :=
  ⟨hQutritRank4Open, 0, hQutritRank4Open_posSemidef, Matrix.PosSemidef.zero,
    finrank_rowSpaceQ_hQutritRank4Open,
    (isFF2DOpenQ_zeroV_iff hQutritRank4Open (by omega)).mpr isFF1DOpenQ_hQutritRank4Open_7,
    fun h => not_isFF1DOpenQ_hQutritRank4Open_8
      ((isFF2DOpenQ_zeroV_iff hQutritRank4Open (by omega)).mp h)⟩

end PU2
