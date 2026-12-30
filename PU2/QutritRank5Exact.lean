module

public import PU2.QutritRank5Branch4

@[expose] public section


/-!
# PU2.QutritRank5Exact: Complete Bijective-`L_z` Hessenberg Closure & Exact Qutrit Rank-5 1D Open Cutoff `= 6`

Completes the unconditional classification of Qutrit (`d = 3`) Rank 5 (`dim K = 4`) over `ℂ`:
1. **Hessenberg NF1 & NF2 Closures** (`hessenberg_nf1_ff`, `hessenberg_nf2_ff`): closes every
   `(g_2, g_3, g_4, g_5, g_6) = (4, 4, 3, 2, 1)` Hessenberg normal form via explicit Cramer
   eliminations, `k0_not_ff6`, `ucol0_dim2_not_ff6`, and periodic/TI-MPS witnesses.
2. **Upper-Triangular Gauge, Physical `GL₃(ℂ)` Change, and Flag Closure**
   (`qutrit_dimK_four_g3_four_bijective_ff`): closes all bijective `L_z : A_2 ≃ A_3` cases.
3. **Flagship Unconditional Theorems**:
   - `qutrit_dimK_four_1d_open_cutoff_upper`: `dim K = 4 → IsFF1DOpenQ h 6 → ∀ L, IsFF1DOpenQ h L`
   - `qutrit_rank_ge_five_1d_open_cutoff_upper`: `5 ≤ rank(h) → IsFF1DOpenQ h 6 → ∀ L, IsFF1DOpenQ h L`
   - `qutrit_rank_five_1d_open_cutoff_exact`: exact 1D open cutoff `= 6` for qutrit rank 5!
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder

private lemma range_vec2_ex {α : Type*} (a b : α) : ({a, b} : Set α) = Set.range ![a, b] := by
  ext x; simp [Matrix.range_cons, Matrix.range_empty]; tauto

private lemma range_vec3_ex {α : Type*} (a b c : α) : ({a, b, c} : Set α) = Set.range ![a, b, c] := by
  ext x; simp [Matrix.range_cons, Matrix.range_empty]; tauto

private lemma range_vec4_ex {α : Type*} (a b c d : α) : ({a, b, c, d} : Set α) = Set.range ![a, b, c, d] := by
  ext x; simp [Matrix.range_cons, Matrix.range_empty]; tauto

private lemma vec3_0 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private lemma vec3_1 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
private lemma vec3_2 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl
private lemma vec4_0 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private lemma vec4_1 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private lemma vec4_2 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma vec4_3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

/-! #### Part 4C: Hessenberg `(4,4,3,2,1)` Classification — NF1 (`α=e₀, β=e₁, γ=e₂`) and NF2 (`α=e₀, β=e₁, γ=e₀+e₁`) -/

/-- Helper: `3 × 3` determinant of 3 elements of `opKerQ h` on 3 coordinates vanishes whenever
    there exist 2 elements of `opKerQ h` supported ONLY outside those 3 coordinates (since `dim K = 4`)! -/
private lemma det3_eq_zero_of_dim4_two_outside (K : Submodule ℂ (TwoQudit 3))
    (hdimK : Module.finrank ℂ K = 4)
    (B₁ B₂ : TwoQudit 3) (hB₁ : B₁ ∈ K) (hB₂ : B₂ ∈ K)
    (hB_li : LinearIndependent ℂ ![B₁, B₂])
    (p₀ p₁ p₂ : Fin 3 × Fin 3)
    (hB₁_zero : B₁ p₀ = 0 ∧ B₁ p₁ = 0 ∧ B₁ p₂ = 0)
    (hB₂_zero : B₂ p₀ = 0 ∧ B₂ p₁ = 0 ∧ B₂ p₂ = 0)
    (X₀ X₁ X₂ : TwoQudit 3) (hX₀ : X₀ ∈ K) (hX₁ : X₁ ∈ K) (hX₂ : X₂ ∈ K) :
    (Matrix.of fun i j : Fin 3 => (![X₀, X₁, X₂] j) (![p₀, p₁, p₂] i)).det = 0 := by
  let proj : K →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun M i => M.val (![p₀, p₁, p₂] i),
      map_add' := fun _ _ => by ext i; simp, map_smul' := fun _ _ => by ext i; simp }
  -- `span {B₁, B₂} ≤ ker proj` ⇒ `dim ker proj ≥ 2` ⇒ `dim range proj ≤ 2`!
  have hker_ge2 : 2 ≤ Module.finrank ℂ (LinearMap.ker proj) := by
    let b1 : LinearMap.ker proj := ⟨⟨B₁, hB₁⟩, by ext i; fin_cases i; exact hB₁_zero.1; exact hB₁_zero.2.1; exact hB₁_zero.2.2⟩
    let b2 : LinearMap.ker proj := ⟨⟨B₂, hB₂⟩, by ext i; fin_cases i; exact hB₂_zero.1; exact hB₂_zero.2.1; exact hB₂_zero.2.2⟩
    have hli : LinearIndependent ℂ ![b1, b2] := by
      refine LinearIndependent.of_comp (K.subtype.comp (LinearMap.ker proj).subtype) ?_
      convert hB_li using 1
      ext i; fin_cases i <;> rfl
    have hle := Submodule.finrank_mono (le_top : Submodule.span ℂ (Set.range ![b1, b2]) ≤ ⊤)
    rw [finrank_span_eq_card hli, finrank_top] at hle; simpa using hle
  have hrg_le2 : Module.finrank ℂ (LinearMap.range proj) ≤ 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker proj; omega
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (![X₀, X₁, X₂] j) (![p₀, p₁, p₂] i)
  have hA_le : LinearMap.range A.mulVecLin ≤ LinearMap.range proj := by
    rintro _ ⟨v, rfl⟩
    refine ⟨v 0 • ⟨X₀, hX₀⟩ + v 1 • ⟨X₁, hX₁⟩ + v 2 • ⟨X₂, hX₂⟩, ?_⟩
    ext i; simp [proj, A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
  by_contra hdet
  have hinj : Function.Injective A.mulVecLin := by
    rw [injective_iff_map_eq_zero]; intro v hv
    by_contra hv0; exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, hv⟩)
  have hrg3 : Module.finrank ℂ (LinearMap.range A.mulVecLin) = 3 := by
    rw [LinearMap.finrank_range_of_inj hinj]; simp
  have hmono := Submodule.finrank_mono hA_le; omega

/-- Helper: if `E₀₁, E₁₂ ∈ K`, `dim K = 4`, and `M_a, M_b ∈ K` have nonzero `2×2` determinant on two
    coordinates `p, q ∉ {(0,1), (1,2)}`, then EVERY `X ∈ K` satisfies the exact `2×2` Cramer relation
    `(M_a p * M_b q - M_a q * M_b p) * X r = (X p * M_b q - X q * M_b p) * M_a r + (M_a p * X q - M_a q * X p) * M_b r`
    at EVERY coordinate `r ∉ {(0,1), (1,2)}`! -/
private lemma cramer2_nf1 (K : Submodule ℂ (TwoQudit 3)) (hdimK : Module.finrank ℂ K = 4)
    (h01 : (fun p : Fin 3 × Fin 3 => if p = (0, 1) then (1 : ℂ) else 0) ∈ K)
    (h12 : (fun p : Fin 3 × Fin 3 => if p = (1, 2) then (1 : ℂ) else 0) ∈ K)
    (Ma Mb X : TwoQudit 3) (hMa : Ma ∈ K) (hMb : Mb ∈ K) (hX : X ∈ K)
    (p q r : Fin 3 × Fin 3)
    (hp : p ≠ (0, 1) ∧ p ≠ (1, 2)) (hq : q ≠ (0, 1) ∧ q ≠ (1, 2)) (hr : r ≠ (0, 1) ∧ r ≠ (1, 2)) :
    (Ma p * Mb q - Ma q * Mb p) * X r =
      (X p * Mb q - X q * Mb p) * Ma r + (Ma p * X q - Ma q * X p) * Mb r := by
  let E01 : TwoQudit 3 := fun x => if x = (0, 1) then 1 else 0
  let E12 : TwoQudit 3 := fun x => if x = (1, 2) then 1 else 0
  have hli : LinearIndependent ℂ ![E01, E12] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
    · simpa [Fin.sum_univ_two, E01, E12] using congr_fun hg (0, 1)
    · simpa [Fin.sum_univ_two, E01, E12] using congr_fun hg (1, 2)
  have hdet := det3_eq_zero_of_dim4_two_outside K hdimK E01 E12 h01 h12 hli p q r
    ⟨by simp [E01, hp.1], by simp [E01, hq.1], by simp [E01, hr.1]⟩
    ⟨by simp [E12, hp.2], by simp [E12, hq.2], by simp [E12, hr.2]⟩
    Ma Mb X hMa hMb hX
  rw [Matrix.det_fin_three] at hdet
  simp only [Matrix.of_apply, vec3_0, vec3_1, vec3_2] at hdet
  linear_combination hdet

/-- Helper: `K = span{E₀₁, E₁₂} ⊕ (ker(c₀ x₀ + c₁ x₁ + c₂ x₂) ⊗ e₀)` (`c₀, c₁, c₂ ≠ 0`) has `¬ IsFF1DOpenQ h 6`! -/
private lemma ucol0_dim2_not_ff6 (h : TwoQuditOp 3) (c0 c1 c2 : ℂ) (hc0 : c0 ≠ 0) (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0)
    (hrules : ∀ M ∈ opKerQ h,
      M (0, 2) = 0 ∧ M (2, 2) = 0 ∧ M (1, 1) = 0 ∧ M (2, 1) = 0 ∧
      c0 * M (0, 0) + c1 * M (1, 0) + c2 * M (2, 0) = 0) :
    ¬ IsFF1DOpenQ h 6 := by
  have hadj : ∀ {L : ℕ} {ψ : QState 3 (Fin L)}, ψ ∈ GroundSpace1DOpenQ h L →
      ∀ (i : Fin L) (hi : i.val + 1 < L) (s : Fin L → Fin 3),
        ψ (setTwoQ s i ⟨i.val + 1, hi⟩ 0 2) = 0 ∧
        ψ (setTwoQ s i ⟨i.val + 1, hi⟩ 2 2) = 0 ∧
        ψ (setTwoQ s i ⟨i.val + 1, hi⟩ 1 1) = 0 ∧
        ψ (setTwoQ s i ⟨i.val + 1, hi⟩ 2 1) = 0 ∧
        c0 * ψ (setTwoQ s i ⟨i.val + 1, hi⟩ 0 0) +
          c1 * ψ (setTwoQ s i ⟨i.val + 1, hi⟩ 1 0) +
          c2 * ψ (setTwoQ s i ⟨i.val + 1, hi⟩ 2 0) = 0 := by
    intro L ψ hψ i hi s
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    exact hrules _ (((applyTwoSiteQ_eq_zero_iff h hne ψ).mp (hψ i hi)) s)
  -- `L = 3`: `Φ ![2, 0, 0] = 0`!
  have hG3_200 : ∀ Φ : QState 3 (Fin 3), Φ ∈ GroundSpace1DOpenQ h 3 → Φ ![2, 0, 0] = 0 := by
    intro Φ hΦ
    have r01 := hadj hΦ 0 (by decide) ![0, 0, 0]
    have r12 := hadj hΦ 1 (by decide) ![2, 0, 0]
    have hs01 : ∀ a b : Fin 3, setTwoQ ![0, 0, 0] 0 ⟨(0 : Fin 3).val + 1, by decide⟩ a b = ![a, b, 0] := fun a b => by
      funext k; fin_cases k <;> simp [setTwoQ]
    have hs12 : ∀ b c : Fin 3, setTwoQ ![2, 0, 0] 1 ⟨(1 : Fin 3).val + 1, by decide⟩ b c = ![2, b, c] := fun b c => by
      funext k; fin_cases k <;> simp [setTwoQ]
    simp_rw [hs01] at r01; simp_rw [hs12] at r12
    have hsum := r12.2.2.2.2
    rw [r01.2.2.2.1, r01.2.1, mul_zero, mul_zero, add_zero, add_zero] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left hc0
  -- `L = 4`: `Ψ ![a, b, c, 0] = 0` for ALL `a, b, c : Fin 3`!
  have hG4_end0 : ∀ Ψ : QState 3 (Fin 4), Ψ ∈ GroundSpace1DOpenQ h 4 → ∀ a b c : Fin 3, Ψ ![a, b, c, 0] = 0 := by
    intro Ψ hΨ
    have r01 : ∀ c : Fin 3, Ψ ![0, 2, c, 0] = 0 ∧ Ψ ![2, 2, c, 0] = 0 ∧ Ψ ![1, 1, c, 0] = 0 ∧ Ψ ![2, 1, c, 0] = 0 ∧
        c0 * Ψ ![0, 0, c, 0] + c1 * Ψ ![1, 0, c, 0] + c2 * Ψ ![2, 0, c, 0] = 0 := fun c => by
      have h' := hadj hΨ 0 (by decide) ![0, 0, c, 0]
      have hs : ∀ a b : Fin 3, setTwoQ ![0, 0, c, 0] 0 ⟨(0 : Fin 4).val + 1, by decide⟩ a b = ![a, b, c, 0] := fun a b => by
        funext k; fin_cases k <;> simp [setTwoQ]
      simpa only [hs] using h'
    have r12 : ∀ a : Fin 3, Ψ ![a, 0, 2, 0] = 0 ∧ Ψ ![a, 2, 2, 0] = 0 ∧ Ψ ![a, 1, 1, 0] = 0 ∧ Ψ ![a, 2, 1, 0] = 0 ∧
        c0 * Ψ ![a, 0, 0, 0] + c1 * Ψ ![a, 1, 0, 0] + c2 * Ψ ![a, 2, 0, 0] = 0 := fun a => by
      have h' := hadj hΨ 1 (by decide) ![a, 0, 0, 0]
      have hs : ∀ b c : Fin 3, setTwoQ ![a, 0, 0, 0] 1 ⟨(1 : Fin 4).val + 1, by decide⟩ b c = ![a, b, c, 0] := fun b c => by
        funext k; fin_cases k <;> simp [setTwoQ]
      simpa only [hs] using h'
    have r23 : ∀ a b : Fin 3, c0 * Ψ ![a, b, 0, 0] + c1 * Ψ ![a, b, 1, 0] + c2 * Ψ ![a, b, 2, 0] = 0 := fun a b => by
      have h' := (hadj hΨ 2 (by decide) ![a, b, 0, 0]).2.2.2.2
      have hs : ∀ c d : Fin 3, setTwoQ ![a, b, 0, 0] 2 ⟨(2 : Fin 4).val + 1, by decide⟩ c d = ![a, b, c, d] := fun c d => by
        funext k; fin_cases k <;> simp [setTwoQ]
      simpa only [hs] using h'
    have g3R : ∀ a : Fin 3, Ψ ![a, 2, 0, 0] = 0 := fun a => by
      have hcn : (fun t : Fin 3 → Fin 3 => Ψ ![a, t 0, t 1, t 2]) ∈ GroundSpace1DOpenQ h 3 := by
        convert cons_mem_groundSpace1DOpenQ hΨ a using 1; ext t; congr 1; funext k; fin_cases k <;> rfl
      exact hG3_200 _ hcn
    have g3L : Ψ ![2, 0, 0, 0] = 0 := by
      have hsn : (fun t : Fin 3 → Fin 3 => Ψ ![t 0, t 1, t 2, 0]) ∈ GroundSpace1DOpenQ h 3 := by
        convert snoc_mem_groundSpace1DOpenQ hΨ 0 using 1; ext t; congr 1; funext k; fin_cases k <;> rfl
      exact hG3_200 _ hsn
    have z1000 : Ψ ![1, 0, 0, 0] = 0 := by
      have h1 := (r12 1).2.2.2.2; rw [(r01 0).2.2.1, g3R 1, mul_zero, mul_zero, add_zero, add_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hc0
    have z0000 : Ψ ![0, 0, 0, 0] = 0 := by
      have h1 := (r01 0).2.2.2.2; rw [z1000, g3L, mul_zero, mul_zero, add_zero, add_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hc0
    have z0100 : Ψ ![0, 1, 0, 0] = 0 := by
      have h1 := (r12 0).2.2.2.2; rw [z0000, g3R 0, mul_zero, mul_zero, zero_add, add_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hc1
    have z0010 : Ψ ![0, 0, 1, 0] = 0 := by
      have h1 := r23 0 0; rw [z0000, (r12 0).1, mul_zero, mul_zero, zero_add, add_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hc1
    have z1010 : Ψ ![1, 0, 1, 0] = 0 := by
      have h1 := r23 1 0; rw [z1000, (r12 1).1, mul_zero, mul_zero, zero_add, add_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hc1
    have z2010 : Ψ ![2, 0, 1, 0] = 0 := by
      have h1 := r23 2 0; rw [g3L, (r12 2).1, mul_zero, mul_zero, zero_add, add_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hc1
    have z0120 : Ψ ![0, 1, 2, 0] = 0 := by
      have h1 := r23 0 1; rw [z0100, (r12 0).2.2.1, mul_zero, mul_zero, add_zero, zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_left hc2
    intro a b c
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl <;>
      first
      | exact z0000 | exact z0010 | exact z0100 | exact z0120
      | exact z1000 | exact z1010 | exact g3L | exact z2010
      | exact g3R _ | exact (r01 _).1 | exact (r01 _).2.1 | exact (r01 _).2.2.1 | exact (r01 _).2.2.2.1
      | exact (r12 _).1 | exact (r12 _).2.1 | exact (r12 _).2.2.1 | exact (r12 _).2.2.2.1
  -- `L = 5`: `Ω s = 0` unless `s 3 = 1 ∧ s 4 = 2`!
  have hG5 : ∀ Ω : QState 3 (Fin 5), Ω ∈ GroundSpace1DOpenQ h 5 →
      ∀ s : Fin 5 → Fin 3, ¬ (s 3 = 1 ∧ s 4 = 2) → Ω s = 0 := by
    intro Ω hΩ s hnot
    have hs : ![s 0, s 1, s 2, s 3, s 4] = s := by funext k; fin_cases k <;> rfl
    rw [← hs]
    by_cases h4 : s 4 = 0
    · rw [h4]
      have hcn : (fun t : Fin 4 → Fin 3 => Ω ![s 0, t 0, t 1, t 2, t 3]) ∈ GroundSpace1DOpenQ h 4 := by
        convert cons_mem_groundSpace1DOpenQ hΩ (s 0) using 1; ext t; congr 1; funext k; fin_cases k <;> rfl
      exact hG4_end0 _ hcn (s 1) (s 2) (s 3)
    · by_cases h3 : s 3 = 0
      · rw [h3]
        have hsn : (fun t : Fin 4 → Fin 3 => Ω ![t 0, t 1, t 2, t 3, s 4]) ∈ GroundSpace1DOpenQ h 4 := by
          convert snoc_mem_groundSpace1DOpenQ hΩ (s 4) using 1; ext t; congr 1; funext k; fin_cases k <;> rfl
        exact hG4_end0 _ hsn (s 0) (s 1) (s 2)
      · have r34 := hadj hΩ 3 (by decide) ![s 0, s 1, s 2, 0, 0]
        have hset : ∀ d e : Fin 3, setTwoQ ![s 0, s 1, s 2, 0, 0] 3 ⟨(3 : Fin 5).val + 1, by decide⟩ d e = ![s 0, s 1, s 2, d, e] :=
          fun d e => by funext k; fin_cases k <;> simp [setTwoQ]
        simp_rw [hset] at r34
        rcases (show s 3 = 1 ∨ s 3 = 2 by omega) with e3 | e3 <;>
          rcases (show s 4 = 1 ∨ s 4 = 2 by omega) with e4 | e4 <;> rw [e3, e4]
        · exact r34.2.2.1
        · exact absurd ⟨e3, e4⟩ hnot
        · exact r34.2.2.2.1
        · exact r34.2.1
  -- `L = 6`: contradiction (`s 4 = 2` from `0..4` and `s 4 = 1` from `1..5`)!
  rintro ⟨Ξ, hΞ_ne, hΞ_mem⟩
  apply hΞ_ne; ext s
  have hs : ![s 0, s 1, s 2, s 3, s 4, s 5] = s := by funext k; fin_cases k <;> rfl
  rw [← hs]
  by_cases h4 : s 4 = 2
  · have hcn : (fun t : Fin 5 → Fin 3 => Ξ ![s 0, t 0, t 1, t 2, t 3, t 4]) ∈ GroundSpace1DOpenQ h 5 := by
      convert cons_mem_groundSpace1DOpenQ hΞ_mem (s 0) using 1; ext t; congr 1; funext k; fin_cases k <;> rfl
    exact hG5 _ hcn ![s 1, s 2, s 3, s 4, s 5] (by simp [h4])
  · have hsn : (fun t : Fin 5 → Fin 3 => Ξ ![t 0, t 1, t 2, t 3, t 4, s 5]) ∈ GroundSpace1DOpenQ h 5 := by
      convert snoc_mem_groundSpace1DOpenQ hΞ_mem (s 5) using 1; ext t; congr 1; funext k; fin_cases k <;> rfl
    exact hG5 _ hsn ![s 0, s 1, s 2, s 3, s 4] (by simp [h4])

/-- **NF1 `C2c` Closure (`K = span{E₀₁, E₁₂, u ⊗ e₀, v ⊗ u}`, `g₃ ≥ 4`, `IsFF1DOpenQ h 6`)**:
    Covers both `u 2 ≠ 0` (change basis `{e₀, e₁, u}` → period-1/2/3/4 or `g₃ ≤ 3`) and
    `u 2 = 0` (Qubit-3, period-4, `g₃ ≤ 3`, or `k0_not_ff6`)! -/
private lemma nf1_c2c_uv_ff (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 4)
    (hdim3 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3))
    (h6 : IsFF1DOpenQ h 6)
    (u v : Qudit 3) (hu_ne : u ≠ 0) (hv_ne : v ≠ 0)
    (hK_eq : opKerQ h = Submodule.span ℂ
      ({ (fun p : Fin 3 × Fin 3 => if p = (0, 1) then (1 : ℂ) else 0),
         (fun p : Fin 3 × Fin 3 => if p = (1, 2) then (1 : ℂ) else 0),
         tensorVecQ u (Pi.single 0 1), tensorVecQ v u } : Set (TwoQudit 3))) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  classical
  let E01 : TwoQudit 3 := fun p => if p = (0, 1) then 1 else 0
  let E12 : TwoQudit 3 := fun p => if p = (1, 2) then 1 else 0
  have hE01 : E01 ∈ opKerQ h := by rw [hK_eq]; exact Submodule.subset_span (Or.inl rfl)
  have hE12 : E12 ∈ opKerQ h := by rw [hK_eq]; exact Submodule.subset_span (Or.inr (Or.inl rfl))
  have hue0 : tensorVecQ u (Pi.single 0 1) ∈ opKerQ h := by rw [hK_eq]; exact Submodule.subset_span (Or.inr (Or.inr (Or.inl rfl)))
  have hvu : tensorVecQ v u ∈ opKerQ h := by rw [hK_eq]; exact Submodule.subset_span (Or.inr (Or.inr (Or.inr rfl)))
  -- Trivial coordinate product/period states when `u` is parallel to `e₀`, `e₁`, or `e₂`:
  by_cases hu_e0 : u 1 = 0 ∧ u 2 = 0
  · have hu0 : u 0 ≠ 0 := fun h0 => hu_ne (by ext i; fin_cases i; exact h0; exact hu_e0.1; exact hu_e0.2)
    have h00 : tensorVecQ (Pi.single 0 1) (Pi.single 0 1) ∈ opKerQ h := by
      have heq : tensorVecQ (Pi.single 0 1) (Pi.single 0 1) = (u 0)⁻¹ • tensorVecQ u (Pi.single 0 1) := by
        ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [tensorVecQ, hu_e0.1, hu_e0.2, inv_mul_cancel₀ hu0]
      rw [heq]; exact (opKerQ h).smul_mem _ hue0
    exact (prodStateQ_ff_all_geometries h ⟨Pi.single 0 1, fun h0 => by have := congr_fun h0 0; simp at this, h00⟩).1
  by_cases hu_e1 : u 0 = 0 ∧ u 2 = 0
  · have hu1 : u 1 ≠ 0 := fun h0 => hu_ne (by ext i; fin_cases i; exact hu_e1.1; exact h0; exact hu_e1.2)
    have h10 : tensorVecQ (Pi.single 1 1) (Pi.single 0 1) ∈ opKerQ h := by
      have heq : tensorVecQ (Pi.single 1 1) (Pi.single 0 1) = (u 1)⁻¹ • tensorVecQ u (Pi.single 0 1) := by
        ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [tensorVecQ, hu_e1.1, hu_e1.2, inv_mul_cancel₀ hu1]
      rw [heq]; exact (opKerQ h).smul_mem _ hue0
    have h01' : tensorVecQ (Pi.single 0 1) (Pi.single 1 1) ∈ opKerQ h := by
      convert hE01 using 1; ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [tensorVecQ, E01]
    exact period2_prodState_imp_ff (fun h0 => by have := congr_fun h0 0; simp at this)
      (fun h0 => by have := congr_fun h0 1; simp at this) h01' h10
  by_cases hu_e2 : u 0 = 0 ∧ u 1 = 0
  · have hu2 : u 2 ≠ 0 := fun h0 => hu_ne (by ext i; fin_cases i; exact hu_e2.1; exact hu_e2.2; exact h0)
    have h20 : tensorVecQ (Pi.single 2 1) (Pi.single 0 1) ∈ opKerQ h := by
      have heq : tensorVecQ (Pi.single 2 1) (Pi.single 0 1) = (u 2)⁻¹ • tensorVecQ u (Pi.single 0 1) := by
        ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [tensorVecQ, hu_e2.1, hu_e2.2, inv_mul_cancel₀ hu2]
      rw [heq]; exact (opKerQ h).smul_mem _ hue0
    have h01' : tensorVecQ (Pi.single 0 1) (Pi.single 1 1) ∈ opKerQ h := by
      convert hE01 using 1; ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [tensorVecQ, E01]
    have h12' : tensorVecQ (Pi.single 1 1) (Pi.single 2 1) ∈ opKerQ h := by
      convert hE12 using 1; ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [tensorVecQ, E12]
    exact period3_prodState_imp_ff (fun h0 => by have := congr_fun h0 0; simp at this)
      (fun h0 => by have := congr_fun h0 1; simp at this) (fun h0 => by have := congr_fun h0 2; simp at this)
      h01' h12' h20
  -- Split on `u 2 ≠ 0` vs `u 2 = 0`!
  by_cases hu2 : u 2 ≠ 0
  · -- Subcase 1 (`u 2 ≠ 0` and `(u 0, u 1) ≠ (0, 0)`): rescale `u' = (u 2)⁻¹ • u = (u0, u1, 1)` and change basis `{e₀, e₁, u'}`!
    let u0 := (u 2)⁻¹ * u 0; let u1 := (u 2)⁻¹ * u 1
    have hu01_nz : u0 ≠ 0 ∨ u1 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hu_e2 ⟨(mul_eq_zero.mp hall.1).resolve_left (inv_ne_zero hu2), (mul_eq_zero.mp hall.2).resolve_left (inv_ne_zero hu2)⟩
    let E : Matrix (Fin 3) (Fin 3) ℂ := ![![1, 0, u0], ![0, 1, u1], ![0, 0, 1]]
    have hE : IsUnit E.det := by rw [isUnit_iff_ne_zero, Matrix.det_fin_three]; simp [E]
    suffices hff1 : ∀ L : ℕ, IsFF1DOpenQ (localBasisOp3 h E) L by
      intro L; exact (isFF1DOpenQ_localBasisOp3_iff h E hE L).mp (hff1 L)
    let h1 := localBasisOp3 h E
    have hdimK1 : Module.finrank ℂ (opKerQ h1) = 4 := by rw [finrank_opKerQ_localBasisOp3 h E hE, hdimK]
    have hdim3_1 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h1 3) := by rw [finrank_gs_localBasisOp3 h E hE 3]; exact hdim3
    let a := v 0 - u0 * v 2; let b := v 1 - u1 * v 2; let c := v 2
    have habc_nz : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
      by_contra hall; push Not at hall; rcases hall with ⟨ha, hb, hc⟩
      apply hv_ne; ext i
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · change v 0 = 0; linear_combination ha + u0 * hc
      · change v 1 = 0; linear_combination hb + u1 * hc
      · exact hc
    let E20 : TwoQudit 3 := fun p => if p = (2, 0) then 1 else 0
    let M2 : TwoQudit 3 := fun p => (if p = (1, 0) then -u0 else 0) + (if p = (1, 1) then -u1 else 0) + (if p = (1, 2) then 1 else 0)
    let M3 : TwoQudit 3 := tensorVecQ ![a, b, c] (Pi.single 2 1)
    have hE01_1 : E01 ∈ opKerQ h1 := by
      rw [mem_opKerQ_localBasisOp3_iff]
      have heq : localBasisE2 E *ᵥ E01 = E01 := by
        ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
          simp [localBasisE2, E, E01, Matrix.mulVec, dotProduct]
      rw [heq]; exact hE01
    have hE20_1 : E20 ∈ opKerQ h1 := by
      rw [mem_opKerQ_localBasisOp3_iff]
      have heq : localBasisE2 E *ᵥ E20 = (u 2)⁻¹ • tensorVecQ u (Pi.single 0 1) := by
        ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
          simp [localBasisE2, E, E20, tensorVecQ, u0, u1, Matrix.mulVec, dotProduct, 
            inv_mul_cancel₀ hu2]
      rw [heq]; exact (opKerQ h).smul_mem _ hue0
    have hM2_1 : M2 ∈ opKerQ h1 := by
      rw [mem_opKerQ_localBasisOp3_iff]
      have heq : localBasisE2 E *ᵥ M2 = E12 := by
        ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
          simp [localBasisE2, E, M2, E12, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
      rw [heq]; exact hE12
    have hM3_1 : M3 ∈ opKerQ h1 := by
      rw [mem_opKerQ_localBasisOp3_iff]
      have heq : localBasisE2 E *ᵥ M3 = (u 2)⁻¹ • tensorVecQ v u := by
        ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
          simp [localBasisE2, E, M3, tensorVecQ, a, b, c, u0, u1, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
            Fin.sum_univ_three] <;> field_simp [hu2] <;> ring
      rw [heq]; exact (opKerQ h).smul_mem _ hvu
    -- Check the 4 periodic-state cases (`a=b=0`, `b=c=0`, `a=c=0`, `a = -c*u0 ∧ b = -c*u1`)!
    by_cases hc1 : a = 0 ∧ b = 0
    · have hc_ne : c ≠ 0 := habc_nz.resolve_left (not_not.mpr hc1.1) |>.resolve_left (not_not.mpr hc1.2)
      have h22 : tensorVecQ (Pi.single 2 1) (Pi.single 2 1) ∈ opKerQ h1 := by
        have heq : tensorVecQ (Pi.single 2 1) (Pi.single 2 1) = c⁻¹ • M3 := by
          ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [tensorVecQ, M3, hc1.1, hc1.2, inv_mul_cancel₀ hc_ne]
        rw [heq]; exact (opKerQ h1).smul_mem _ hM3_1
      exact (prodStateQ_ff_all_geometries h1 ⟨Pi.single 2 1, fun h0 => by have := congr_fun h0 2; simp at this, h22⟩).1
    by_cases hc2 : b = 0 ∧ c = 0
    · have ha_ne : a ≠ 0 := habc_nz.resolve_right (not_or.mpr ⟨not_not.mpr hc2.1, not_not.mpr hc2.2⟩)
      have h02 : tensorVecQ (Pi.single 0 1) (Pi.single 2 1) ∈ opKerQ h1 := by
        have heq : tensorVecQ (Pi.single 0 1) (Pi.single 2 1) = a⁻¹ • M3 := by
          ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [tensorVecQ, M3, hc2.1, hc2.2, inv_mul_cancel₀ ha_ne]
        rw [heq]; exact (opKerQ h1).smul_mem _ hM3_1
      have h20' : tensorVecQ (Pi.single 2 1) (Pi.single 0 1) ∈ opKerQ h1 := by
        convert hE20_1 using 1; ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [tensorVecQ, E20]
      exact period2_prodState_imp_ff (fun h0 => by have := congr_fun h0 0; simp at this)
        (fun h0 => by have := congr_fun h0 2; simp at this) h02 h20'
    by_cases hc3 : a = 0 ∧ c = 0
    · have hb_ne : b ≠ 0 := (habc_nz.resolve_left (not_not.mpr hc3.1)).resolve_right (not_not.mpr hc3.2)
      have h12' : tensorVecQ (Pi.single 1 1) (Pi.single 2 1) ∈ opKerQ h1 := by
        have heq : tensorVecQ (Pi.single 1 1) (Pi.single 2 1) = b⁻¹ • M3 := by
          ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [tensorVecQ, M3, hc3.1, hc3.2, inv_mul_cancel₀ hb_ne]
        rw [heq]; exact (opKerQ h1).smul_mem _ hM3_1
      have h01' : tensorVecQ (Pi.single 0 1) (Pi.single 1 1) ∈ opKerQ h1 := by
        convert hE01_1 using 1; ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [tensorVecQ, E01]
      have h20' : tensorVecQ (Pi.single 2 1) (Pi.single 0 1) ∈ opKerQ h1 := by
        convert hE20_1 using 1; ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [tensorVecQ, E20]
      exact period3_prodState_imp_ff (fun h0 => by have := congr_fun h0 0; simp at this)
        (fun h0 => by have := congr_fun h0 1; simp at this) (fun h0 => by have := congr_fun h0 2; simp at this)
        h01' h12' h20'
    by_cases hc4 : a = -c * u0 ∧ b = -c * u1
    · -- `v = c • e₂` in original basis `h`: `e₀ → e₁ → e₂ → u → e₀` (period-4)!
      have hc_ne : c ≠ 0 := by intro h0; simp only [h0, neg_zero, zero_mul] at hc4; exact hc1 hc4
      have hv_e2 : v 0 = 0 ∧ v 1 = 0 := ⟨by linear_combination hc4.1, by linear_combination hc4.2⟩
      have h2u : tensorVecQ (Pi.single 2 1) u ∈ opKerQ h := by
        have heq : tensorVecQ (Pi.single 2 1) u = c⁻¹ • tensorVecQ v u := by
          ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
            simp [tensorVecQ, hv_e2.1, hv_e2.2, show v 2 = c from rfl, ← mul_assoc, inv_mul_cancel₀ hc_ne]
        rw [heq]; exact (opKerQ h).smul_mem _ hvu
      have h01' : tensorVecQ (Pi.single 0 1) (Pi.single 1 1) ∈ opKerQ h := by
        convert hE01 using 1; ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [tensorVecQ, E01]
      have h12' : tensorVecQ (Pi.single 1 1) (Pi.single 2 1) ∈ opKerQ h := by
        convert hE12 using 1; ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [tensorVecQ, E12]
      have hff_orig := period4_prodState_imp_ff (fun h0 => by have := congr_fun h0 0; simp at this)
        (fun h0 => by have := congr_fun h0 1; simp at this) (fun h0 => by have := congr_fun h0 2; simp at this)
        hu_ne h01' h12' h2u hue0
      intro L; exact (isFF1DOpenQ_localBasisOp3_iff h E hE L).mpr (hff_orig L)
    -- Otherwise: prove `dim G_3(h1) ≤ 3`, contradicting `4 ≤ dim G_3(h1)`!
    exfalso
    -- Notice `a ≠ 0 ∨ c ≠ 0` (since NOT `hc3`)! So `{E01, E20, M2, M3}` is a basis of `opKerQ h1`!
    have hac_nz : a ≠ 0 ∨ c ≠ 0 := by by_contra hall; push Not at hall; exact hc3 hall
    have hli4 : LinearIndependent ℂ ![E01, E20, M2, M3] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hg3 : g 3 = 0 := by
        rcases hac_nz with ha | hc
        · have h0 := congr_fun hg (0, 2); simp [Fin.sum_univ_four, E01, E20, M2, M3, tensorVecQ] at h0
          exact h0.resolve_right ha
        · have h0 := congr_fun hg (2, 2); simp [Fin.sum_univ_four, E01, E20, M2, M3, tensorVecQ] at h0
          exact h0.resolve_right hc
      have hg2 : g 2 = 0 := by simpa [Fin.sum_univ_four, hg3, E01, E20, M2, M3] using congr_fun hg (1, 2)
      intro i; fin_cases i
      · simpa [Fin.sum_univ_four, hg2, hg3, E01, E20, M2, M3] using congr_fun hg (0, 1)
      · simpa [Fin.sum_univ_four, hg2, hg3, E01, E20, M2, M3] using congr_fun hg (2, 0)
      · exact hg2
      · exact hg3
    have hK1_eq : opKerQ h1 = Submodule.span ℂ {E01, E20, M2, M3} := by
      have hle : Submodule.span ℂ {E01, E20, M2, M3} ≤ opKerQ h1 := by
        rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl | rfl)
        · exact hE01_1
        · exact hE20_1
        · exact hM2_1
        · exact hM3_1
      refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
      have hset : Submodule.span ℂ {E01, E20, M2, M3} = Submodule.span ℂ (Set.range ![E01, E20, M2, M3]) := by
        congr 1; exact range_vec4_ex _ _ _ _
      rw [hset, finrank_span_eq_card hli4, hdimK1]; simp
    -- Extract coordinate functionals `lm, mu : TwoQudit 3 →ₗ ℂ` on `opKerQ h1`!
    let muF : TwoQudit 3 →ₗ[ℂ] ℂ :=
      if a = 0 then { toFun := fun X => c⁻¹ * X (2, 2), map_add' := fun _ _ => by simp [mul_add], map_smul' := fun _ _ => by simp; ring }
      else { toFun := fun X => a⁻¹ * X (0, 2), map_add' := fun _ _ => by simp [mul_add], map_smul' := fun _ _ => by simp; ring }
    let lmF : TwoQudit 3 →ₗ[ℂ] ℂ :=
      { toFun := fun X => X (1, 2) - b * muF X,
        map_add' := fun _ _ => by simp [map_add]; ring,
        map_smul' := fun _ _ => by simp [map_smul]; ring }
    have hX_rules : ∀ X ∈ opKerQ h1,
        X (0, 0) = 0 ∧ X (2, 1) = 0 ∧
        X (0, 2) = a * muF X ∧ X (2, 2) = c * muF X ∧
        X (1, 0) = -u0 * lmF X ∧ X (1, 1) = -u1 * lmF X ∧ X (1, 2) = lmF X + b * muF X := by
      intro X hX; rw [hK1_eq] at hX
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
      · rintro _ (rfl | rfl | rfl | rfl)
        · by_cases ha : a = 0 <;> simp [E01, muF, lmF, ha]
        · by_cases ha : a = 0 <;> simp [E20, muF, lmF, ha]
        · by_cases ha : a = 0 <;> simp [M2, muF, lmF, ha]
        · have hmu : muF M3 = 1 := by
            by_cases ha : a = 0
            · have hc' : c ≠ 0 := hac_nz.resolve_left (not_not.mpr ha)
              simp [muF, ha, M3, tensorVecQ, inv_mul_cancel₀ hc']
            · simp [muF, ha, M3, tensorVecQ]
          have hlm : lmF M3 = 0 := by simp [lmF, hmu, M3, tensorVecQ]
          simp [hmu, hlm, M3, tensorVecQ]
      · simp
      · rintro _ _ _ _ ⟨a1,a2,a3,a4,a5,a6,a7⟩ ⟨b1,b2,b3,b4,b5,b6,b7⟩
        refine ⟨by simp [a1,b1], by simp [a2,b2], ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [Pi.add_apply, map_add]
        · linear_combination a3 + b3
        · linear_combination a4 + b4
        · linear_combination a5 + b5
        · linear_combination a6 + b6
        · linear_combination a7 + b7
      · rintro α _ _ ⟨a1,a2,a3,a4,a5,a6,a7⟩
        refine ⟨by simp [a1], by simp [a2], ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [Pi.smul_apply, smul_eq_mul, map_smul]
        · linear_combination α * a3
        · linear_combination α * a4
        · linear_combination α * a5
        · linear_combination α * a6
        · linear_combination α * a7
    -- Project `G_3(h1)` onto the 3 coordinates `(lmF(sR 0), muF(sL 0), Φ(2, 0, 1))` and prove INJECTIVE!
    let sL (Φ : GroundSpace1DOpenQ h1 3) (k : Fin 3) : TwoQudit 3 := fun p => Φ.val ![p.1, p.2, k]
    let sR (Φ : GroundSpace1DOpenQ h1 3) (i : Fin 3) : TwoQudit 3 := fun p => Φ.val ![i, p.1, p.2]
    have hsL_add : ∀ Φ₁ Φ₂, sL (Φ₁ + Φ₂) 0 = sL Φ₁ 0 + sL Φ₂ 0 := fun _ _ => rfl
    have hsR_add : ∀ Φ₁ Φ₂, sR (Φ₁ + Φ₂) 0 = sR Φ₁ 0 + sR Φ₂ 0 := fun _ _ => rfl
    have hsL_smul : ∀ (α : ℂ) Φ, sL (α • Φ) 0 = α • sL Φ 0 := fun _ _ => rfl
    have hsR_smul : ∀ (α : ℂ) Φ, sR (α • Φ) 0 = α • sR Φ 0 := fun _ _ => rfl
    let π3 : GroundSpace1DOpenQ h1 3 →ₗ[ℂ] (Fin 3 → ℂ) :=
      { toFun := fun Φ => ![lmF (sR Φ 0), muF (sL Φ 0), Φ.val ![2, 0, 1]]
        map_add' := fun Φ₁ Φ₂ => by
          ext i; fin_cases i
          · exact (congr_arg lmF (hsR_add Φ₁ Φ₂)).trans (map_add lmF _ _)
          · exact (congr_arg muF (hsL_add Φ₁ Φ₂)).trans (map_add muF _ _)
          · rfl
        map_smul' := fun α Φ => by
          ext i; fin_cases i
          · exact (congr_arg lmF (hsR_smul α Φ)).trans (map_smul lmF _ _)
          · exact (congr_arg muF (hsL_smul α Φ)).trans (map_smul muF _ _)
          · simp }
    have hπ3_inj : Function.Injective π3 := by
      rw [injective_iff_map_eq_zero]; intro Φ h0
      have hLm0 : lmF (sR Φ 0) = 0 := congr_fun h0 0
      have hmu0 : muF (sL Φ 0) = 0 := congr_fun h0 1
      have h201 : Φ.val ![2, 0, 1] = 0 := congr_fun h0 2
      have hL : ∀ k : Fin 3,
          Φ.val ![0, 0, k] = 0 ∧ Φ.val ![2, 1, k] = 0 ∧
          Φ.val ![0, 2, k] = a * muF (sL Φ k) ∧ Φ.val ![2, 2, k] = c * muF (sL Φ k) ∧
          Φ.val ![1, 0, k] = -u0 * lmF (sL Φ k) ∧ Φ.val ![1, 1, k] = -u1 * lmF (sL Φ k) ∧
          Φ.val ![1, 2, k] = lmF (sL Φ k) + b * muF (sL Φ k) := fun k =>
        hX_rules (sL Φ k) (sliceSpanL3_le_opKerQ h1 (Submodule.subset_span ⟨Φ.val, Φ.2, k, rfl⟩))
      have hR : ∀ i : Fin 3,
          Φ.val ![i, 0, 0] = 0 ∧ Φ.val ![i, 2, 1] = 0 ∧
          Φ.val ![i, 0, 2] = a * muF (sR Φ i) ∧ Φ.val ![i, 2, 2] = c * muF (sR Φ i) ∧
          Φ.val ![i, 1, 0] = -u0 * lmF (sR Φ i) ∧ Φ.val ![i, 1, 1] = -u1 * lmF (sR Φ i) ∧
          Φ.val ![i, 1, 2] = lmF (sR Φ i) + b * muF (sR Φ i) := fun i =>
        hX_rules (sR Φ i) (sliceSpanR3_le_opKerQ h1 (Submodule.subset_span ⟨Φ.val, Φ.2, i, rfl⟩))
      -- Exact equations from `hL` & `hR`:
      have hLm2 : lmF (sR Φ 2) = 0 := by
        have e0 : -u0 * lmF (sR Φ 2) = 0 := (hR 2).2.2.2.2.1.symm.trans (hL 0).2.1
        have e1 : -u1 * lmF (sR Φ 2) = 0 := (hR 2).2.2.2.2.2.1.symm.trans (hL 1).2.1
        rcases hu01_nz with h | h
        · exact (mul_eq_zero.mp e0).resolve_left (neg_ne_zero.mpr h)
        · exact (mul_eq_zero.mp e1).resolve_left (neg_ne_zero.mpr h)
      have hMu2b : b * muF (sR Φ 2) = 0 := by
        linear_combination -(hR 2).2.2.2.2.2.2 + (hL 2).2.1 - hLm2
      have hMu0a : a * muF (sR Φ 0) = 0 := (hR 0).2.2.1.symm.trans (hL 2).1
      have hmu1a : a * muF (sL Φ 1) = 0 := (hL 1).2.2.1.symm.trans (hR 0).2.1
      have hmu1c : c * muF (sL Φ 1) = 0 := (hL 1).2.2.2.1.symm.trans (hR 2).2.1
      have hmu1 : muF (sL Φ 1) = 0 := by
        rcases hac_nz with ha | hc
        · exact (mul_eq_zero.mp hmu1a).resolve_left ha
        · exact (mul_eq_zero.mp hmu1c).resolve_left hc
      have hlm1 : lmF (sL Φ 1) = 0 := by
        linear_combination -(hL 1).2.2.2.2.2.2 + (hR 1).2.1 - b * hmu1
      have hmu2_Mu : a * muF (sL Φ 2) = c * muF (sR Φ 0) ∧ c * muF (sL Φ 2) = c * muF (sR Φ 2) :=
        ⟨(hL 2).2.2.1.symm.trans (hR 0).2.2.2.1, (hL 2).2.2.2.1.symm.trans (hR 2).2.2.2.1⟩
      -- Show `mu2 = Mu0 = Mu2 = lm0 = lm2 = Lm1 = Mu1 = 0` in BOTH `c ≠ 0` and `c = 0`!
      have hall0 : muF (sL Φ 2) = 0 ∧ muF (sR Φ 0) = 0 ∧ muF (sR Φ 2) = 0 ∧
          lmF (sL Φ 0) = 0 ∧ lmF (sL Φ 2) = 0 ∧ lmF (sR Φ 1) = 0 ∧ muF (sR Φ 1) = 0 := by
        have e_lm0_u0 : -u0 * lmF (sL Φ 0) = 0 := (hL 0).2.2.2.2.1.symm.trans (hR 1).1
        have e_lm0_u1 : -u1 * lmF (sL Φ 0) = -u0 * lmF (sR Φ 1) := (hL 0).2.2.2.2.2.1.symm.trans (hR 1).2.2.2.2.1
        have e_Lm1_u1 : -u1 * lmF (sR Φ 1) = 0 := (hR 1).2.2.2.2.2.1.symm.trans ((hL 1).2.2.2.2.2.1.trans (by rw [hlm1, mul_zero]))
        have e_lm2_a : -u0 * lmF (sL Φ 2) = a * muF (sR Φ 1) := (hL 2).2.2.2.2.1.symm.trans (hR 1).2.2.1
        have e_lm2_b : -u1 * lmF (sL Φ 2) = lmF (sR Φ 1) + b * muF (sR Φ 1) := (hL 2).2.2.2.2.2.1.symm.trans (hR 1).2.2.2.2.2.2
        have e_lm2_c : lmF (sL Φ 2) + b * muF (sL Φ 2) = c * muF (sR Φ 1) := (hL 2).2.2.2.2.2.2.symm.trans (hR 1).2.2.2.1
        by_cases hc : c ≠ 0
        · have hMu2_eq : muF (sR Φ 2) = muF (sL Φ 2) := mul_left_cancel₀ hc hmu2_Mu.2.symm
          have hmu2 : muF (sL Φ 2) = 0 := by
            by_cases ha : a ≠ 0
            · have hMu0 : muF (sR Φ 0) = 0 := (mul_eq_zero.mp hMu0a).resolve_left ha
              have h1 := hmu2_Mu.1; rw [hMu0, mul_zero] at h1
              exact (mul_eq_zero.mp h1).resolve_left ha
            · push Not at ha
              have hb : b ≠ 0 := fun hb => hc1 ⟨ha, hb⟩
              have hMu2 : muF (sR Φ 2) = 0 := (mul_eq_zero.mp hMu2b).resolve_left hb
              rwa [hMu2_eq] at hMu2
          have hMu2 : muF (sR Φ 2) = 0 := hMu2_eq.trans hmu2
          have hMu0 : muF (sR Φ 0) = 0 := (mul_eq_zero.mp (by rw [hmu2, mul_zero] at hmu2_Mu; exact hmu2_Mu.1.symm)).resolve_left hc
          have hlm2_eq : lmF (sL Φ 2) = c * muF (sR Φ 1) := by rw [hmu2, mul_zero, add_zero] at e_lm2_c; exact e_lm2_c
          have hMu1_a : (a + c * u0) * muF (sR Φ 1) = 0 := by linear_combination -e_lm2_a - u0 * hlm2_eq
          have hLm1_eq : lmF (sR Φ 1) = -(b + c * u1) * muF (sR Φ 1) := by linear_combination -e_lm2_b - u1 * hlm2_eq
          have hLm1 : lmF (sR Φ 1) = 0 := by
            by_cases hu1 : u1 ≠ 0
            · exact (mul_eq_zero.mp e_Lm1_u1).resolve_left (neg_ne_zero.mpr hu1)
            · push Not at hu1; have hu0 : u0 ≠ 0 := hu01_nz.resolve_right (not_not.mpr hu1)
              have hlm0 : lmF (sL Φ 0) = 0 := (mul_eq_zero.mp e_lm0_u0).resolve_left (neg_ne_zero.mpr hu0)
              rw [hlm0, mul_zero] at e_lm0_u1
              exact (mul_eq_zero.mp e_lm0_u1.symm).resolve_left (neg_ne_zero.mpr hu0)
          have hMu1_b : (b + c * u1) * muF (sR Φ 1) = 0 := by linear_combination hLm1_eq - hLm1
          have hMu1 : muF (sR Φ 1) = 0 := by
            by_cases h1 : a + c * u0 ≠ 0
            · exact (mul_eq_zero.mp hMu1_a).resolve_left h1
            · have h2 : b + c * u1 ≠ 0 := fun h2 => hc4 ⟨by linear_combination not_not.mp h1, by linear_combination h2⟩
              exact (mul_eq_zero.mp hMu1_b).resolve_left h2
          have hlm2 : lmF (sL Φ 2) = 0 := by rw [hlm2_eq, hMu1, mul_zero]
          have hlm0 : lmF (sL Φ 0) = 0 := by
            rcases hu01_nz with hu0 | hu1
            · exact (mul_eq_zero.mp e_lm0_u0).resolve_left (neg_ne_zero.mpr hu0)
            · rw [hLm1, mul_zero] at e_lm0_u1
              exact (mul_eq_zero.mp e_lm0_u1).resolve_left (neg_ne_zero.mpr hu1)
          exact ⟨hmu2, hMu0, hMu2, hlm0, hlm2, hLm1, hMu1⟩
        · push Not at hc
          have ha : a ≠ 0 := fun ha => hc3 ⟨ha, hc⟩
          have hb : b ≠ 0 := fun hb => hc2 ⟨hb, hc⟩
          have hmu2 : muF (sL Φ 2) = 0 := (mul_eq_zero.mp (by rw [hc, zero_mul] at hmu2_Mu; exact hmu2_Mu.1)).resolve_left ha
          have hMu0 : muF (sR Φ 0) = 0 := (mul_eq_zero.mp hMu0a).resolve_left ha
          have hMu2 : muF (sR Φ 2) = 0 := (mul_eq_zero.mp hMu2b).resolve_left hb
          have hlm2 : lmF (sL Φ 2) = 0 := by rw [hmu2, hc, mul_zero, zero_mul, add_zero] at e_lm2_c; exact e_lm2_c
          have hMu1 : muF (sR Φ 1) = 0 := (mul_eq_zero.mp (by rw [hlm2, mul_zero] at e_lm2_a; exact e_lm2_a.symm)).resolve_left ha
          have hLm1 : lmF (sR Φ 1) = 0 := by rw [hlm2, hMu1, mul_zero, mul_zero, add_zero] at e_lm2_b; exact e_lm2_b.symm
          have hlm0 : lmF (sL Φ 0) = 0 := by
            rcases hu01_nz with hu0 | hu1
            · exact (mul_eq_zero.mp e_lm0_u0).resolve_left (neg_ne_zero.mpr hu0)
            · rw [hLm1, mul_zero] at e_lm0_u1
              exact (mul_eq_zero.mp e_lm0_u1).resolve_left (neg_ne_zero.mpr hu1)
          exact ⟨hmu2, hMu0, hMu2, hlm0, hlm2, hLm1, hMu1⟩
      obtain ⟨hmu2, hMu0, hMu2, hlm0, hlm2, hLm1, hMu1⟩ := hall0
      apply Subtype.ext; ext s
      have hs : ![s 0, s 1, s 2] = s := by funext k; fin_cases k <;> rfl
      rw [← hs]; change Φ.val ![s 0, s 1, s 2] = 0
      rcases (show s 0 = 0 ∨ s 0 = 1 ∨ s 0 = 2 by omega) with h0 | h0 | h0 <;>
      rcases (show s 1 = 0 ∨ s 1 = 1 ∨ s 1 = 2 by omega) with h1 | h1 | h1 <;>
      rcases (show s 2 = 0 ∨ s 2 = 1 ∨ s 2 = 2 by omega) with h2 | h2 | h2 <;>
      rw [h0, h1, h2] <;>
        first
        | exact h201
        | exact (hL 0).1 | exact (hL 1).1 | exact (hL 2).1 | exact (hL 0).2.1 | exact (hL 1).2.1 | exact (hL 2).2.1
        | exact (hR 1).1 | exact (hR 2).1 | exact (hR 0).2.1 | exact (hR 1).2.1 | exact (hR 2).2.1
        | (rw [(hR 0).2.2.2.2.1, hLm0, mul_zero])
        | (rw [(hR 0).2.2.2.2.2.1, hLm0, mul_zero])
        | (rw [(hR 0).2.2.2.2.2.2, hLm0, hMu0, mul_zero, add_zero])
        | (rw [(hL 0).2.2.1, hmu0, mul_zero])
        | (rw [(hL 2).2.2.1, hmu2, mul_zero])
        | (rw [(hL 0).2.2.2.1, hmu0, mul_zero])
        | (rw [(hL 2).2.2.2.1, hmu2, mul_zero])
        | (rw [(hL 1).2.2.2.2.1, hlm1, mul_zero])
        | (rw [(hL 2).2.2.2.2.1, hlm2, mul_zero])
        | (rw [(hL 0).2.2.2.2.2.1, hlm0, mul_zero])
        | (rw [(hL 1).2.2.2.2.2.1, hlm1, mul_zero])
        | (rw [(hL 2).2.2.2.2.2.1, hlm2, mul_zero])
        | (rw [(hL 0).2.2.2.2.2.2, hlm0, hmu0, mul_zero, add_zero])
        | (rw [(hL 2).2.2.2.2.2.2, hlm2, hmu2, mul_zero, add_zero])
        | (rw [(hR 2).2.2.1, hMu2, mul_zero])
    have hle := LinearMap.finrank_le_finrank_of_injective hπ3_inj; simp at hle; omega
  · -- Subcase 2 (`u 2 = 0`, so `u 0 ≠ 0` and `u 1 ≠ 0`!):
    push Not at hu2
    have hu0 : u 0 ≠ 0 := fun h0 => hu_e1 ⟨h0, hu2⟩
    have hu1 : u 1 ≠ 0 := fun h0 => hu_e0 ⟨h0, hu2⟩
    by_cases hv2 : v 2 = 0
    · -- `v 2 = 0`: `E01, u ⊗ e₀, v ⊗ u ∈ opKerQ h ⊓ tensorSubspace S S` (`S = span{e₀, e₁}`) → Qubit-3 product state!
      let S : Submodule ℂ (Qudit 3) := Submodule.span ℂ {Pi.single (0 : Fin 3) (1 : ℂ), Pi.single 1 1}
      have hdimS : Module.finrank ℂ S = 2 := by
        have hli : LinearIndependent ℂ ![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), (Pi.single 1 1 : Qudit 3)] := by
          rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
          · simpa [Fin.sum_univ_two] using congr_fun hg 0
          · simpa [Fin.sum_univ_two] using congr_fun hg 1
        have hset : S = Submodule.span ℂ (Set.range ![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), (Pi.single 1 1 : Qudit 3)]) := by
          dsimp only [S]; congr 1; exact range_vec2_ex _ _
        rw [hset, finrank_span_eq_card hli]; simp
      have hmemS : ∀ w : Qudit 3, w 2 = 0 → w ∈ S := fun w hw2 => by
        rw [Submodule.mem_span_pair]; refine ⟨w 0, w 1, ?_⟩; ext i; fin_cases i <;> simp [hw2]
      have h3le : Submodule.span ℂ {E01, tensorVecQ u (Pi.single 0 1), tensorVecQ v u} ≤ opKerQ h ⊓ tensorSubspace S S := by
        rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl)
        · exact ⟨hE01, (mem_tensorSubspace_iff_slices S S _).mpr ⟨fun _ => hmemS _ (by simp [E01]), fun _ => hmemS _ (by simp [E01])⟩⟩
        · exact ⟨hue0, (mem_tensorSubspace_iff_slices S S _).mpr ⟨fun _ => hmemS _ (by simp [tensorVecQ, hu2]), fun _ => hmemS _ (by simp [tensorVecQ])⟩⟩
        · exact ⟨hvu, (mem_tensorSubspace_iff_slices S S _).mpr ⟨fun _ => hmemS _ (by simp [tensorVecQ, hv2]), fun _ => hmemS _ (by simp [tensorVecQ, hu2])⟩⟩
      have h3ge : 3 ≤ Module.finrank ℂ ↥(opKerQ h ⊓ tensorSubspace S S) := by
        let A := Submodule.span ℂ ({E01, tensorVecQ u (Pi.single 0 1), tensorVecQ v u} : Set (TwoQudit 3))
        have hsup : A ⊔ Submodule.span ℂ ({E12} : Set (TwoQudit 3)) = opKerQ h := by
          rw [hK_eq, ← Submodule.span_union]
          congr 1; ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ((rfl | rfl | rfl) | rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
            · exact Or.inr (Or.inl rfl)
          · rintro (rfl | rfl | rfl | rfl)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr rfl
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inl (Or.inr (Or.inr rfl))
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq A (Submodule.span ℂ ({E12} : Set (TwoQudit 3)))
        rw [hsup, hdimK, finrank_span_singleton (fun h0 => by have := congr_fun h0 (1, 2); simp [E12] at this)] at hsum
        have hmono : Module.finrank ℂ A ≤ Module.finrank ℂ ↥(opKerQ h ⊓ tensorSubspace S S) := Submodule.finrank_mono h3le
        omega
      exact (qubit_subspace_dimK_ge_three_imp_prodState h S hdimS h3ge).2
    · -- `v 2 ≠ 0`: split on `v 1 = 0 ∧ v 0 = 0` (period-4), `v 1 = 0 ∧ v 0 ≠ 0` (`k0_not_ff6`), `v 1 ≠ 0` (`g₃ ≤ 3`)!
      by_cases hv1 : v 1 = 0
      · by_cases hv0 : v 0 = 0
        · -- `v = v 2 • e₂`: `e₀ → e₁ → e₂ → u → e₀` (period-4)!
          have h2u : tensorVecQ (Pi.single 2 1) u ∈ opKerQ h := by
            have heq : tensorVecQ (Pi.single 2 1) u = (v 2)⁻¹ • tensorVecQ v u := by
              ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [tensorVecQ, hv0, hv1, ← mul_assoc, inv_mul_cancel₀ hv2]
            rw [heq]; exact (opKerQ h).smul_mem _ hvu
          have h01' : tensorVecQ (Pi.single 0 1) (Pi.single 1 1) ∈ opKerQ h := by
            convert hE01 using 1; ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [tensorVecQ, E01]
          have h12' : tensorVecQ (Pi.single 1 1) (Pi.single 2 1) ∈ opKerQ h := by
            convert hE12 using 1; ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [tensorVecQ, E12]
          exact period4_prodState_imp_ff (fun h0 => by have := congr_fun h0 0; simp at this)
            (fun h0 => by have := congr_fun h0 1; simp at this) (fun h0 => by have := congr_fun h0 2; simp at this)
            hu_ne h01' h12' h2u hue0
        · -- `v 0 ≠ 0, v 1 = 0, v 2 ≠ 0`: diagonal scale `E = diag(u 0, u 1, (u 0 / v 0) * v 2)` maps `h` to `K₀`, contradicting `h6`!
          exfalso
          let c2 := u 0 * (v 0)⁻¹ * v 2
          have hc2_ne : c2 ≠ 0 := mul_ne_zero (mul_ne_zero hu0 (inv_ne_zero hv0)) hv2
          let E : Matrix (Fin 3) (Fin 3) ℂ := ![![u 0, 0, 0], ![0, u 1, 0], ![0, 0, c2]]
          have hE : IsUnit E.det := by
            rw [isUnit_iff_ne_zero, Matrix.det_fin_three]; simpa [E] using mul_ne_zero (mul_ne_zero hu0 hu1) hc2_ne
          have h6' : IsFF1DOpenQ (localBasisOp3 h E) 6 := (isFF1DOpenQ_localBasisOp3_iff h E hE 6).mpr h6
          refine k0_not_ff6 (localBasisOp3 h E) (fun M hM => ?_) h6'
          rw [mem_opKerQ_localBasisOp3_iff, hK_eq] at hM
          -- Every `N ∈ opKerQ h` satisfies: `N(0,2)=0, N(2,2)=0, N(1,1)=0, u1*N(2,0)=u0*N(2,1), v0*u1*N(0,0)=v0*u0*N(1,0)+u1*v2*N(2,0)`?
          -- Even simpler: compute `N := localBasisE2 E *ᵥ M` entrywise (`N(i,j) = E i i * E j j * M(i,j)`)!
          have hN_rules : ∀ N ∈ Submodule.span ℂ ({E01, E12, tensorVecQ u (Pi.single 0 1), tensorVecQ v u} : Set (TwoQudit 3)),
              N (0, 2) = 0 ∧ N (2, 2) = 0 ∧ N (1, 1) = 0 ∧
              u 1 * N (2, 0) = u 0 * N (2, 1) ∧
              v 2 * u 1 * N (0, 0) = v 2 * u 0 * N (1, 0) + v 0 * u 1 * N (2, 0) := by
            intro N hN; refine Submodule.span_induction ?_ ?_ ?_ ?_ hN
            · rintro _ (rfl | rfl | rfl | rfl)
              · simp [E01]
              · simp [E12]
              · refine ⟨by simp [tensorVecQ], by simp [tensorVecQ, hu2], by simp [tensorVecQ], by simp [tensorVecQ, hu2], by simp [tensorVecQ, hu2]; ring⟩
              · refine ⟨by simp [tensorVecQ, hu2], by simp [tensorVecQ, hu2], by simp [tensorVecQ, hv1], by simp [tensorVecQ]; ring, by simp [tensorVecQ, hv1]; ring⟩
            · simp
            · rintro _ _ _ _ ⟨a1,a2,a3,a4,a5⟩ ⟨b1,b2,b3,b4,b5⟩
              refine ⟨by simp [a1,b1], by simp [a2,b2], by simp [a3,b3], ?_, ?_⟩ <;> simp only [Pi.add_apply]
              · linear_combination a4 + b4
              · linear_combination a5 + b5
            · rintro α _ _ ⟨a1,a2,a3,a4,a5⟩
              refine ⟨by simp [a1], by simp [a2], by simp [a3], ?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
              · linear_combination α * a4
              · linear_combination α * a5
          obtain ⟨r02, r22, r11, r2021, r00⟩ := hN_rules _ hM
          have hdiag : ∀ i j : Fin 3, (localBasisE2 E *ᵥ M) (i, j) = E i i * E j j * M (i, j) := fun i j => by
            fin_cases i <;> fin_cases j <;>
              simp [localBasisE2, E, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
          simp only [hdiag, E, vec3_0, vec3_1, vec3_2] at r02 r22 r11 r2021 r00
          refine ⟨(mul_eq_zero.mp r02).resolve_left (mul_ne_zero hu0 hc2_ne),
            (mul_eq_zero.mp r22).resolve_left (mul_ne_zero hc2_ne hc2_ne),
            (mul_eq_zero.mp r11).resolve_left (mul_ne_zero hu1 hu1), ?_, ?_⟩
          · exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hu1 hc2_ne) hu0) (by linear_combination r2021)
          · dsimp [c2] at r00; field_simp [hv0] at r00; exact r00
      · -- `v 2 ≠ 0, v 1 ≠ 0`: prove `dim G_3(h) ≤ 3`, contradicting `4 ≤ dim G_3(h)`!
        exfalso
        let E : Matrix (Fin 3) (Fin 3) ℂ := ![![u 0, 0, 0], ![0, u 1, 0], ![0, 0, 1]]
        have hE : IsUnit E.det := by rw [isUnit_iff_ne_zero, Matrix.det_fin_three]; simpa [E] using mul_ne_zero hu0 hu1
        let h1 := localBasisOp3 h E
        have hdim3_1 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h1 3) := by rw [finrank_gs_localBasisOp3 h E hE 3]; exact hdim3
        let a := (u 0)⁻¹ * v 0; let b := (u 1)⁻¹ * v 1; let c := v 2
        have hb : b ≠ 0 := mul_ne_zero (inv_ne_zero hu1) hv1
        have hc : c ≠ 0 := hv2
        have hrules1 : ∀ M ∈ opKerQ h1,
            M (0, 2) = 0 ∧ M (2, 2) = 0 ∧
            c * M (1, 1) = b * M (2, 0) ∧ M (2, 0) = M (2, 1) ∧
            c * (M (0, 0) - M (1, 0)) = (a - b) * M (2, 0) := by
          intro M hM; rw [mem_opKerQ_localBasisOp3_iff, hK_eq] at hM
          have hN : ∀ N ∈ Submodule.span ℂ ({E01, E12, tensorVecQ u (Pi.single 0 1), tensorVecQ v u} : Set (TwoQudit 3)),
              N (0, 2) = 0 ∧ N (2, 2) = 0 ∧
              v 2 * u 0 * N (1, 1) = v 1 * u 1 * N (2, 0) ∧
              u 1 * N (2, 0) = u 0 * N (2, 1) ∧
              v 2 * (u 1 * N (0, 0) - u 0 * N (1, 0)) = (v 0 * u 1 - v 1 * u 0) * N (2, 0) := by
            intro N hN; refine Submodule.span_induction ?_ ?_ ?_ ?_ hN
            · rintro _ (rfl | rfl | rfl | rfl)
              · simp [E01]
              · simp [E12]
              · refine ⟨by simp [tensorVecQ], by simp [tensorVecQ, hu2], by simp [tensorVecQ, hu2], by simp [tensorVecQ, hu2], by simp [tensorVecQ, hu2, mul_comm]⟩
              · refine ⟨by simp [tensorVecQ, hu2], by simp [tensorVecQ, hu2], by simp [tensorVecQ]; ring, by simp [tensorVecQ]; ring, by simp [tensorVecQ]; ring⟩
            · simp
            · rintro _ _ _ _ ⟨a1,a2,a3,a4,a5⟩ ⟨b1,b2,b3,b4,b5⟩
              refine ⟨by simp [a1,b1], by simp [a2,b2], ?_, ?_, ?_⟩ <;> simp only [Pi.add_apply]
              · linear_combination a3 + b3
              · linear_combination a4 + b4
              · linear_combination a5 + b5
            · rintro α _ _ ⟨a1,a2,a3,a4,a5⟩
              refine ⟨by simp [a1], by simp [a2], ?_, ?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
              · linear_combination α * a3
              · linear_combination α * a4
              · linear_combination α * a5
          obtain ⟨r02, r22, r11, r2021, r00⟩ := hN _ hM
          have hdiag : ∀ i j : Fin 3, (localBasisE2 E *ᵥ M) (i, j) = E i i * E j j * M (i, j) := fun i j => by
            fin_cases i <;> fin_cases j <;>
              simp [localBasisE2, E, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
          simp only [hdiag, E, vec3_0, vec3_1, vec3_2] at r02 r22 r11 r2021 r00
          refine ⟨(mul_eq_zero.mp r02).resolve_left (mul_ne_zero hu0 one_ne_zero),
            (mul_eq_zero.mp r22).resolve_left (mul_ne_zero one_ne_zero one_ne_zero), ?_, ?_, ?_⟩
          · dsimp [b, c]; field_simp [hu1]; apply mul_left_cancel₀ (mul_ne_zero hu0 hu1); linear_combination r11
          · exact mul_left_cancel₀ (mul_ne_zero hu1 hu0) (by linear_combination r2021)
          · dsimp [a, b, c]; field_simp [hu0, hu1]; apply mul_left_cancel₀ hu0; linear_combination r00
        -- Project `G_3(h1)` onto `(Φ(2,0,0), Φ(0,0,1), Φ(0,1,2))` and prove INJECTIVE!
        let π3 : GroundSpace1DOpenQ h1 3 →ₗ[ℂ] (Fin 3 → ℂ) :=
          { toFun := fun Φ => ![Φ.val ![2, 0, 0], Φ.val ![0, 0, 1], Φ.val ![0, 1, 2]],
            map_add' := fun _ _ => by ext i; fin_cases i <;> simp,
            map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
        have hπ3_inj : Function.Injective π3 := by
          rw [injective_iff_map_eq_zero]; intro Φ h0
          have z200 : Φ.val ![2, 0, 0] = 0 := congr_fun h0 0
          have z001 : Φ.val ![0, 0, 1] = 0 := congr_fun h0 1
          have z012 : Φ.val ![0, 1, 2] = 0 := congr_fun h0 2
          have hL := fun k => hrules1 (fun p => Φ.val ![p.1, p.2, k]) (sliceSpanL3_le_opKerQ h1 (Submodule.subset_span ⟨Φ.val, Φ.2, k, rfl⟩))
          have hR := fun i => hrules1 (fun p => Φ.val ![i, p.1, p.2]) (sliceSpanR3_le_opKerQ h1 (Submodule.subset_span ⟨Φ.val, Φ.2, i, rfl⟩))
          have z202 : Φ.val ![2, 0, 2] = 0 := (hR 2).1
          have z212 : Φ.val ![2, 1, 2] = 0 := (hL 2).2.2.2.1.symm.trans z202
          have z112 : Φ.val ![1, 1, 2] = 0 := (mul_eq_zero.mp (by rw [(hL 2).2.2.1, z202, mul_zero])).resolve_left hc
          have z220 : Φ.val ![2, 2, 0] = 0 := (hL 0).2.1
          have z221 : Φ.val ![2, 2, 1] = 0 := (hL 1).2.1
          have z120 : Φ.val ![1, 2, 0] = 0 := by
            have h1' := (hR 1).2.2.2.1; have h2' := (hR 1).2.2.1
            have z111 : Φ.val ![1, 1, 1] = 0 := by
              have z211 : Φ.val ![2, 1, 1] = 0 := (mul_eq_zero.mp (by rw [(hR 2).2.2.1, z220, mul_zero])).resolve_left hc
              have z201 : Φ.val ![2, 0, 1] = 0 := (hL 1).2.2.2.1.trans z211
              exact (mul_eq_zero.mp (by rw [(hL 1).2.2.1, z201, mul_zero])).resolve_left hc
            exact (mul_eq_zero.mp (by rw [← h2', z111, mul_zero])).resolve_left hb
          have z121 : Φ.val ![1, 2, 1] = 0 := (hR 1).2.2.2.1.symm.trans z120
          have z211 : Φ.val ![2, 1, 1] = 0 := (mul_eq_zero.mp (by rw [(hR 2).2.2.1, z220, mul_zero])).resolve_left hc
          have z201 : Φ.val ![2, 0, 1] = 0 := (hL 1).2.2.2.1.trans z211
          have z111 : Φ.val ![1, 1, 1] = 0 := (mul_eq_zero.mp (by rw [(hL 1).2.2.1, z201, mul_zero])).resolve_left hc
          have z101 : Φ.val ![1, 0, 1] = 0 := by
            have h1' := (hL 1).2.2.2.2; rw [z001, z201, mul_zero] at h1'
            have := (mul_eq_zero.mp h1').resolve_left hc; linear_combination -this
          have z011 : Φ.val ![0, 1, 1] = 0 := (mul_eq_zero.mp (by rw [(hR 0).2.2.1, (hL 0).1, mul_zero])).resolve_left hc
          have z210 : Φ.val ![2, 1, 0] = 0 := (hL 0).2.2.2.1.symm.trans z200
          have z110 : Φ.val ![1, 1, 0] = 0 := (mul_eq_zero.mp (by rw [(hL 0).2.2.1, z200, mul_zero])).resolve_left hc
          have z100 : Φ.val ![1, 0, 0] = 0 := by
            have h1' := (hR 1).2.2.2.2; rw [z110, z120, mul_zero] at h1'
            have := (mul_eq_zero.mp h1').resolve_left hc; linear_combination this
          have z000 : Φ.val ![0, 0, 0] = 0 := by
            have h1' := (hL 0).2.2.2.2; rw [z100, z200, mul_zero] at h1'
            have := (mul_eq_zero.mp h1').resolve_left hc; linear_combination this
          have z010 : Φ.val ![0, 1, 0] = 0 := by
            have h1' := (hR 0).2.2.2.2; rw [z000, (hL 0).1, mul_zero] at h1'
            have := (mul_eq_zero.mp h1').resolve_left hc; linear_combination -this
          have z102 : Φ.val ![1, 0, 2] = 0 := (hR 1).1
          have z002 : Φ.val ![0, 0, 2] = 0 := (hR 0).1
          apply Subtype.ext; ext s
          have hs : ![s 0, s 1, s 2] = s := by funext k; fin_cases k <;> rfl
          rw [← hs]
          rcases (show s 0 = 0 ∨ s 0 = 1 ∨ s 0 = 2 by omega) with h0 | h0 | h0 <;>
          rcases (show s 1 = 0 ∨ s 1 = 1 ∨ s 1 = 2 by omega) with h1 | h1 | h1 <;>
          rcases (show s 2 = 0 ∨ s 2 = 1 ∨ s 2 = 2 by omega) with h2 | h2 | h2 <;>
          rw [h0, h1, h2] <;>
            first
            | exact z000 | exact z001 | exact z002 | exact z010 | exact z011 | exact z012
            | exact z100 | exact z101 | exact z102 | exact z110 | exact z111 | exact z112
            | exact z120 | exact z121 | exact z200 | exact z201 | exact z202
            | exact z210 | exact z211 | exact z212 | exact z220 | exact z221
            | exact (hL 0).1 | exact (hL 1).1 | exact (hL 2).1
            | exact (hL 2).2.1 | exact (hR 1).2.1
        have hle := LinearMap.finrank_le_finrank_of_injective hπ3_inj; simp at hle; omega

/-- Helper (extracted from `hessenberg_nf1_ff`): `t1 ≠ 0` closure. -/
private lemma hessenberg_nf1_t1_ne_ff
    (h : TwoQuditOp 3) (hdimK : Module.finrank ℂ (opKerQ h) = 4)
    (R : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ)
    (hM_mem : ∀ (i : Fin 4), i ≠ 0 → ∀ (j : Fin 4), (fun p : Fin 3 × Fin 3 => (R p.2 * R p.1) i j) ∈ opKerQ h)
    (him_rk : ∀ c : Fin 4 → ℂ, (∀ a : Fin 3, ∀ j : Fin 4, ∑ i : Fin 4, c i * R a i j = 0) → c = 0)
    (hhess : ∀ a : Fin 3, R a 2 0 = 0 ∧ R a 3 0 = 0 ∧ R a 3 1 = 0)
    (hal : R 0 1 0 = 1 ∧ R 1 1 0 = 0 ∧ R 2 1 0 = 0)
    (hbe : R 0 2 1 = 0 ∧ R 1 2 1 = 1 ∧ R 2 2 1 = 0)
    (hga : R 0 3 2 = 0 ∧ R 1 3 2 = 0 ∧ R 2 3 2 = 1)
    (hgauge : R 0 1 1 = 0 ∧ R 1 2 2 = 0 ∧ R 2 3 3 = 0 ∧ R 0 1 2 = 0 ∧ R 1 2 3 = 0 ∧ R 0 1 3 = 0)
    (hE01 : (fun p : Fin 3 × Fin 3 => if p = (0, 1) then (1 : ℂ) else 0) ∈ opKerQ h)
    (hE12 : (fun p : Fin 3 × Fin 3 => if p = (1, 2) then (1 : ℂ) else 0) ∈ opKerQ h)
    (hprod_e : ∀ k : Fin 3, (fun p : Fin 3 × Fin 3 => if p = (k, k) then (1 : ℂ) else 0) ∈ opKerQ h → ∀ L : ℕ, IsFF1DOpenQ h L)
    (hd2 : R 2 1 1 = 0) (hg0 : R 0 2 2 = 0) (hd1 : R 1 1 1 = 0) (ht1 : R 1 3 3 ≠ 0) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  let M : Fin 4 → Fin 4 → TwoQudit 3 := fun i j p => (R p.2 * R p.1) i j
  let E01 : TwoQudit 3 := fun p => if p = (0, 1) then 1 else 0
  let E12 : TwoQudit 3 := fun p => if p = (1, 2) then 1 else 0
  let p0 := R 0 0 0; let p1 := R 1 0 0; let p2 := R 2 0 0
  let q0 := R 0 0 1; let q1 := R 1 0 1; let q2 := R 2 0 1
  let r0 := R 0 0 2; let r1 := R 1 0 2; let r2 := R 2 0 2
  let s0 := R 0 0 3; let s1 := R 1 0 3; let s2 := R 2 0 3
  let d1 := R 1 1 1; let d2 := R 2 1 1
  let e1 := R 1 1 2; let e2 := R 2 1 2
  let f1 := R 1 1 3; let f2 := R 2 1 3
  let g0 := R 0 2 2; let g2 := R 2 2 2
  let h0 := R 0 2 3; let h2 := R 2 2 3
  let t0 := R 0 3 3; let t1 := R 1 3 3
  have hcram := fun Ma Mb X hMa hMb hX p q r hp hq hr =>
    cramer2_nf1 (opKerQ h) hdimK hE01 hE12 Ma Mb X hMa hMb hX p q r hp hq hr
  have hcr := fun (i : Fin 4) (hi : i ≠ 0) (j : Fin 4) (r : Fin 3 × Fin 3) (hr : r ≠ (0, 1) ∧ r ≠ (1, 2)) =>
    hcram (M 3 2) (M 3 3) (M i j) (hM_mem 3 (by decide) 2) (hM_mem 3 (by decide) 3) (hM_mem i hi j)
      (2, 1) (1, 1) r (by decide) (by decide) hr
  by_cases he1 : e1 ≠ 0
  · -- `e1 ≠ 0` ⇒ `h0 = t0 = h2 = 0` ⇒ `M(3,3) = t1^2 • E11 ∈ K` (product state!)
    have hh0 : h0 = 0 := by
      have h1 := hcr 2 (by decide) 2 (0, 2) (by decide)
      simp only [M, Matrix.mul_apply, Fin.sum_univ_four, 
        (hhess 1).1, (hhess 1).2.1, (hhess 1).2.2, (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
        hbe.2.1, hbe.2.2, hga.1, hga.2.1, hga.2.2,
        hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.1, hgauge.2.2.2.2.2,
        show R 0 2 2 = 0 from hg0] at h1
      have hmul : t1 * (e1 * h0) = 0 := by dsimp [t1, e1, h0]; linear_combination -h1
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ht1)).resolve_left he1
    have ht0 : t0 = 0 := by
      have h1 := hcr 2 (by decide) 2 (1, 0) (by decide)
      simp only [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2,
        (hhess 1).1, (hhess 1).2.1, (hhess 1).2.2, 
        hbe.1, hbe.2.1, hga.1, hga.2.1, hga.2.2,
        hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.2.1, 
        show R 0 2 2 = 0 from hg0] at h1
      have hmul : t1 ^ 2 * (e1 * t0) = 0 := by dsimp [t1, e1, t0]; linear_combination -h1
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 ht1))).resolve_left he1
    have hh2 : h2 = 0 := by
      have h1 := hcr 1 (by decide) 1 (2, 2) (by decide)
      simp only [M, Matrix.mul_apply, Fin.sum_univ_four, 
        (hhess 1).2.1, (hhess 1).2.2, (hhess 2).2.1, (hhess 2).2.2,
        hal.2.1, hal.2.2, hbe.2.1, hbe.2.2, hga.2.1, hga.2.2,
        hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.2.1, 
        show R 1 1 1 = 0 from hd1, show R 2 1 1 = 0 from hd2] at h1
      have hmul : t1 * (e1 * h2) = 0 := by dsimp [t1, e1, h2]; linear_combination -h1
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ht1)).resolve_left he1
    refine hprod_e 1 ?_
    have heq : (fun p : Fin 3 × Fin 3 => if p = (1, 1) then (1 : ℂ) else 0) = (t1 ^ 2)⁻¹ • M 3 3 := by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
        simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2,
          (hhess 1).2.1, (hhess 1).2.2, (hhess 2).2.1, (hhess 2).2.2,
          hga.1, hga.2.1, hga.2.2, hgauge.2.2.1, hgauge.2.2.2.2.1,
          show R 0 2 3 = 0 from hh0, show R 0 3 3 = 0 from ht0, show R 2 2 3 = 0 from hh2,
          show R 1 3 3 = t1 from rfl, ← pow_two, inv_mul_cancel₀ (pow_ne_zero 2 (show t1 ≠ 0 from ht1))]
    rw [heq]; exact (opKerQ h).smul_mem _ (hM_mem 3 (by decide) 3)
  · -- `e1 = 0` ⇒ `row 0 = (f1 * t0 / t1) * row 3`, contradicting `him_rk`!
    push Not at he1; exfalso
    have hzero_cr : ∀ (i j : Fin 4) (hi : i ≠ 0) (r : Fin 3 × Fin 3) (hr : r ≠ (0, 1) ∧ r ≠ (1, 2)),
        t1 ^ 3 * M i j r = t1 ^ 2 * M i j (2, 1) * M 3 2 r + t1 * M i j (1, 1) * M 3 3 r := fun i j hi r hr => by
      have h1 := hcr i hi j r hr
      have hm32_21 : M 3 2 (2, 1) = t1 := by
        simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 1).2.1, (hhess 1).2.2, hga.2.2, hga.2.1, t1]
      have hm32_11 : M 3 2 (1, 1) = 0 := by
        simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 1).2.1, (hhess 1).2.2, hga.2.1, hgauge.2.1]
      have hm33_21 : M 3 3 (2, 1) = 0 := by
        simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 1).2.1, (hhess 1).2.2, hga.2.1, hgauge.2.2.1]
      have hm33_11 : M 3 3 (1, 1) = t1 ^ 2 := by
        simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 1).2.1, (hhess 1).2.2, hga.2.1, t1, pow_two]
      rw [hm32_21, hm32_11, hm33_21, hm33_11] at h1; linear_combination h1
    have hp0 : p0 = 0 := by
      have h1 := hzero_cr 1 0 (by decide) (0, 0) (by decide)
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2, (hhess 1).1, (hhess 1).2.1, 
        (hhess 2).1, (hhess 2).2.1, hal.1, hal.2.1, hal.2.2, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2, show R 1 1 1 = 0 from hd1] at h1
      exact h1.resolve_left ht1
    have hp1 : p1 = 0 := by
      have h1 := hzero_cr 1 0 (by decide) (1, 0) (by decide)
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, (hhess 1).1, (hhess 1).2.1, 
        (hhess 2).1, (hhess 2).2.1, hal.1, hal.2.1, hal.2.2, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2, show R 1 1 1 = 0 from hd1] at h1
      exact h1.resolve_left ht1
    have hp2 : p2 = 0 := by
      have h1 := hzero_cr 1 0 (by decide) (2, 0) (by decide)
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, (hhess 1).1, (hhess 1).2.1, 
        (hhess 2).1, (hhess 2).2.1, hal.1, hal.2.1, hal.2.2, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2, show R 1 1 1 = 0 from hd1] at h1
      exact h1.resolve_left ht1
    have hq0 : q0 = 0 := by
      have h1 := hzero_cr 1 1 (by decide) (0, 0) (by decide)
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, (hhess 1).2.2,
        (hhess 2).2.2, hal.1, hal.2.1, hbe.1, hbe.2.1, hbe.2.2, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2,
        show R 1 1 1 = 0 from hd1, show R 2 1 1 = 0 from hd2, show R 1 1 2 = 0 from he1] at h1
      exact h1.resolve_left ht1
    have hq1 : q1 = 0 := by
      have h1 := hzero_cr 1 1 (by decide) (1, 0) (by decide)
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, (hhess 1).2.2,
        (hhess 2).2.2, hal.1, hal.2.1, hbe.2.1, hbe.2.2, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2,
        show R 1 1 1 = 0 from hd1, show R 2 1 1 = 0 from hd2, show R 1 1 2 = 0 from he1] at h1
      exact h1.resolve_left ht1
    have hq2 : q2 = 0 := by
      have h1 := hzero_cr 1 1 (by decide) (2, 0) (by decide)
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, (hhess 1).2.2,
        (hhess 2).2.2, hal.1, hal.2.1, hbe.2.1, hbe.2.2, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2,
        show R 1 1 1 = 0 from hd1, show R 2 1 1 = 0 from hd2, show R 1 1 2 = 0 from he1] at h1
      exact h1.resolve_left ht1
    have hr0 : r0 = 0 := by
      have h1 := hzero_cr 1 2 (by decide) (0, 0) (by decide)
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, 
        hal.1, hal.2.1, hga.1, hga.2.1, hga.2.2, hgauge.1, hgauge.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2,
        show R 1 1 1 = 0 from hd1, show R 1 1 2 = 0 from he1] at h1
      exact h1.resolve_left ht1
    have hr1 : r1 = 0 := by
      have h1 := hzero_cr 1 2 (by decide) (1, 0) (by decide)
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, 
        hal.1, hal.2.1, hga.1, hga.2.1, hga.2.2, hgauge.1, hgauge.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2,
        show R 1 1 1 = 0 from hd1, show R 1 1 2 = 0 from he1] at h1
      exact h1.resolve_left ht1
    have hr2 : r2 * t1 = f1 * t0 := by
      have h1 := hzero_cr 1 2 (by decide) (2, 0) (by decide)
      simp only [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, 
        hal.1, hal.2.1, hga.1, hga.2.1, hga.2.2,
        hgauge.1, hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2,
        show R 1 1 1 = 0 from hd1, show R 1 1 2 = 0 from he1] at h1
      have h2 : t1 ^ 2 * (r2 * t1 - f1 * t0) = 0 := by dsimp [t1, r2, f1, t0]; linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 ht1))
    have hs0 : s0 * t1 = f1 * t0 ^ 2 := by
      have h1 := hzero_cr 1 3 (by decide) (0, 0) (by decide)
      simp only [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, 
        hal.1, hal.2.1, hga.1, 
        hgauge.1, hgauge.2.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.1, hgauge.2.2.2.2.2,
        show R 1 1 1 = 0 from hd1, show R 1 1 2 = 0 from he1, show R 0 2 2 = 0 from hg0] at h1
      have h2 : t1 ^ 2 * (s0 * t1 - f1 * t0 ^ 2) = 0 := by dsimp [t1, s0, f1, t0]; linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 ht1))
    have hs1 : s1 = f1 * t0 := by
      have h1 := hzero_cr 1 3 (by decide) (1, 0) (by decide)
      simp only [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, 
        hal.1, hal.2.1, hga.1, hga.2.1, 
        hgauge.1, hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.1, hgauge.2.2.2.2.2,
        show R 1 1 1 = 0 from hd1, show R 1 1 2 = 0 from he1] at h1
      have h2 : t1 ^ 3 * (s1 - f1 * t0) = 0 := by dsimp [t1, s1, f1, t0]; linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (pow_ne_zero 3 ht1))
    have hs2 : s2 = 0 := by
      have h1 := hzero_cr 1 3 (by decide) (2, 0) (by decide)
      simp only [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, 
        hal.1, hal.2.1, hga.1, hga.2.2,
        hgauge.1, hgauge.2.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.1, hgauge.2.2.2.2.2,
        show R 1 1 1 = 0 from hd1, show R 1 1 2 = 0 from he1] at h1
      have h2 : t1 ^ 3 * s2 = 0 := by dsimp [t1, s2]; linear_combination h1
      exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 3 ht1)
    have hc0 := him_rk ![t1, 0, 0, -(f1 * t0)] fun a j => by
      rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
        simp only [Fin.sum_univ_four, vec4_0, vec4_1, vec4_2, vec4_3, zero_mul, add_zero, 
          (hhess 0).2.1, (hhess 0).2.2, (hhess 1).2.1, (hhess 1).2.2, (hhess 2).2.1, (hhess 2).2.2,
          hga.1, hga.2.1, hga.2.2, hgauge.2.2.1,
          show R 0 0 0 = 0 from hp0, show R 1 0 0 = 0 from hp1, show R 2 0 0 = 0 from hp2,
          show R 0 0 1 = 0 from hq0, show R 1 0 1 = 0 from hq1, show R 2 0 1 = 0 from hq2,
          show R 0 0 2 = 0 from hr0, show R 1 0 2 = 0 from hr1, show R 2 0 3 = 0 from hs2]
      all_goals dsimp [r2, s0, s1, t0, t1, f1] at hr2 hs0 hs1 ⊢
      all_goals first | ring1 | linear_combination hr2 | linear_combination hs0 | linear_combination (R 1 3 3) * hs1
    exact ht1 (congr_fun hc0 0)

/-- Helper (extracted from `hessenberg_nf1_ff`): `t1 = 0, t0 ≠ 0` closure. -/
private lemma hessenberg_nf1_t0_ne_ff
    (h : TwoQuditOp 3) (hdimK : Module.finrank ℂ (opKerQ h) = 4)
    (R : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ)
    (hM_mem : ∀ (i : Fin 4), i ≠ 0 → ∀ (j : Fin 4), (fun p : Fin 3 × Fin 3 => (R p.2 * R p.1) i j) ∈ opKerQ h)
    (him_rk : ∀ c : Fin 4 → ℂ, (∀ a : Fin 3, ∀ j : Fin 4, ∑ i : Fin 4, c i * R a i j = 0) → c = 0)
    (hhess : ∀ a : Fin 3, R a 2 0 = 0 ∧ R a 3 0 = 0 ∧ R a 3 1 = 0)
    (hal : R 0 1 0 = 1 ∧ R 1 1 0 = 0 ∧ R 2 1 0 = 0)
    (hbe : R 0 2 1 = 0 ∧ R 1 2 1 = 1 ∧ R 2 2 1 = 0)
    (hga : R 0 3 2 = 0 ∧ R 1 3 2 = 0 ∧ R 2 3 2 = 1)
    (hgauge : R 0 1 1 = 0 ∧ R 1 2 2 = 0 ∧ R 2 3 3 = 0 ∧ R 0 1 2 = 0 ∧ R 1 2 3 = 0 ∧ R 0 1 3 = 0)
    (hE01 : (fun p : Fin 3 × Fin 3 => if p = (0, 1) then (1 : ℂ) else 0) ∈ opKerQ h)
    (hE12 : (fun p : Fin 3 × Fin 3 => if p = (1, 2) then (1 : ℂ) else 0) ∈ opKerQ h)
    (hprod_e : ∀ k : Fin 3, (fun p : Fin 3 × Fin 3 => if p = (k, k) then (1 : ℂ) else 0) ∈ opKerQ h → ∀ L : ℕ, IsFF1DOpenQ h L)
    (hd2 : R 2 1 1 = 0) (hg0 : R 0 2 2 = 0) (ht1 : R 1 3 3 = 0) (ht0 : R 0 3 3 ≠ 0) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  let M : Fin 4 → Fin 4 → TwoQudit 3 := fun i j p => (R p.2 * R p.1) i j
  let E01 : TwoQudit 3 := fun p => if p = (0, 1) then 1 else 0
  let E12 : TwoQudit 3 := fun p => if p = (1, 2) then 1 else 0
  let p0 := R 0 0 0; let p1 := R 1 0 0; let p2 := R 2 0 0
  let q0 := R 0 0 1; let q1 := R 1 0 1; let q2 := R 2 0 1
  let r0 := R 0 0 2; let r1 := R 1 0 2; let r2 := R 2 0 2
  let s0 := R 0 0 3; let s1 := R 1 0 3; let s2 := R 2 0 3
  let d1 := R 1 1 1; let d2 := R 2 1 1
  let e1 := R 1 1 2; let e2 := R 2 1 2
  let f1 := R 1 1 3; let f2 := R 2 1 3
  let g0 := R 0 2 2; let g2 := R 2 2 2
  let h0 := R 0 2 3; let h2 := R 2 2 3
  let t0 := R 0 3 3; let t1 := R 1 3 3
  have hcram := fun Ma Mb X hMa hMb hX p q r hp hq hr =>
    cramer2_nf1 (opKerQ h) hdimK hE01 hE12 Ma Mb X hMa hMb hX p q r hp hq hr
  have hzero_cr : ∀ (i j : Fin 4) (hi : i ≠ 0) (r : Fin 3 × Fin 3) (hr : r ≠ (0, 1) ∧ r ≠ (1, 2)),
      t0 ^ 3 * M i j r = t0 ^ 2 * M i j (2, 0) * M 3 2 r + t0 * M i j (0, 0) * M 3 3 r := fun i j hi r hr => by
    have h1 := hcram (M 3 2) (M 3 3) (M i j) (hM_mem 3 (by decide) 2) (hM_mem 3 (by decide) 3) (hM_mem i hi j)
      (2, 0) (0, 0) r (by decide) (by decide) hr
    have hm32_20 : M 3 2 (2, 0) = t0 := by
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, hga.1, hga.2.2, t0]
    have hm32_00 : M 3 2 (0, 0) = 0 := by
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, hga.1]
    have hm33_20 : M 3 3 (2, 0) = 0 := by
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, hga.1, hgauge.2.2.1]
    have hm33_00 : M 3 3 (0, 0) = t0 ^ 2 := by
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, hga.1, t0, pow_two]
    rw [hm32_20, hm32_00, hm33_20, hm33_00] at h1; linear_combination h1
  by_cases hh02 : h0 = 0 ∧ h2 = 0
  · -- `h0 = h2 = 0` ⇒ `M(3,3) = t0^2 • E00 ∈ K` (product state!)
    refine hprod_e 0 ?_
    have heq : (fun p : Fin 3 × Fin 3 => if p = (0, 0) then (1 : ℂ) else 0) = (t0 ^ 2)⁻¹ • M 3 3 := by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
        simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2,
          (hhess 1).2.1, (hhess 1).2.2, (hhess 2).2.1, (hhess 2).2.2,
          hga.1, hga.2.1, hga.2.2, hgauge.2.2.1, hgauge.2.2.2.2.1,
          show R 0 2 3 = 0 from hh02.1, show R 2 2 3 = 0 from hh02.2, show R 1 3 3 = 0 from ht1,
          show R 0 3 3 = t0 from rfl, ← pow_two, inv_mul_cancel₀ (pow_ne_zero 2 (show t0 ≠ 0 from ht0))]
    rw [heq]; exact (opKerQ h).smul_mem _ (hM_mem 3 (by decide) 3)
  · exfalso
    -- First kill `e1, e2, f1, f2, p1, q1, r1, s1`!
    have he1 : e1 = 0 := by
      have h1 := hzero_cr 2 2 (by decide) (1, 1) (by decide)
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, 
        (hhess 1).1, (hhess 1).2.1, (hhess 1).2.2, 
        hbe.1, hbe.2.1, hga.1, hga.2.1, hga.2.2,
        hgauge.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.1, 
        show R 0 2 2 = 0 from hg0, show R 1 3 3 = 0 from ht1] at h1
      exact h1.resolve_left ht0
    have he2 : e2 = 0 := by
      have h1 := hzero_cr 2 2 (by decide) (2, 1) (by decide)
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, 
        (hhess 1).1, (hhess 1).2.1, (hhess 1).2.2, 
        hbe.1, hbe.2.1, hga.1, hga.2.1, hga.2.2,
        hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.1, 
        show R 0 2 2 = 0 from hg0, show R 1 3 3 = 0 from ht1] at h1
      exact h1.resolve_left ht0
    have hf1 : f1 = 0 := by
      have h1 := hzero_cr 2 3 (by decide) (1, 1) (by decide)
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, 
        (hhess 1).1, (hhess 1).2.1, (hhess 1).2.2, 
        hbe.1, hbe.2.1, hga.2.1, 
        hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.2.1, hgauge.2.2.2.2.2,
        show R 0 2 2 = 0 from hg0, show R 1 3 3 = 0 from ht1] at h1
      exact h1.resolve_left ht0
    have hf2 : f2 = 0 := by
      have h1 := hzero_cr 2 3 (by decide) (2, 1) (by decide)
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, 
        (hhess 1).1, (hhess 1).2.1, (hhess 1).2.2, 
        hbe.1, hbe.2.1, hga.2.1, hga.2.2,
        hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.2.1, hgauge.2.2.2.2.2,
        show R 0 2 2 = 0 from hg0, show R 1 3 3 = 0 from ht1] at h1
      exact h1.resolve_left ht0
    have hM23_02 : g2 * h0 * t0 - h0 ^ 2 + h2 * t0 ^ 2 = 0 := by
      have h1 := hzero_cr 2 3 (by decide) (0, 2) (by decide)
      simp only [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, 
        (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
        hbe.1, hbe.2.2, hga.1, hga.2.2,
        hgauge.2.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2,
        show R 0 2 2 = 0 from hg0] at h1
      have h2' : t0 ^ 2 * (g2 * h0 * t0 - h0 ^ 2 + h2 * t0 ^ 2) = 0 := by dsimp [t0, g2, h0, h2]; linear_combination h1
      exact (mul_eq_zero.mp h2').resolve_left (pow_ne_zero 2 ht0)
    have hM22_22 : g2 ^ 2 * t0 - g2 * h0 + h2 * t0 = 0 := by
      have h1 := hzero_cr 2 2 (by decide) (2, 2) (by decide)
      simp only [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, 
        (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
        hbe.1, hbe.2.2, hga.1, hga.2.2,
        hgauge.2.2.1, hgauge.2.2.2.1, 
        show R 0 2 2 = 0 from hg0] at h1
      have h2' : t0 ^ 2 * (g2 ^ 2 * t0 - g2 * h0 + h2 * t0) = 0 := by dsimp [t0, g2, h0, h2]; linear_combination h1
      exact (mul_eq_zero.mp h2').resolve_left (pow_ne_zero 2 ht0)
    have hh0_ne : h0 ≠ 0 := by
      intro hh0
      have hh2 : h2 = 0 := (mul_eq_zero.mp (by rw [hh0] at hM23_02; linear_combination hM23_02)).resolve_right (pow_ne_zero 2 ht0)
      exact hh02 ⟨hh0, hh2⟩
    have hg2_ne : g2 ≠ 0 := by
      intro hg2
      have hh2 : h2 = 0 := (mul_eq_zero.mp (by rw [hg2] at hM22_22; linear_combination hM22_22)).resolve_right ht0
      have : h0 ^ 2 = 0 := by rw [hg2, hh2] at hM23_02; linear_combination -hM23_02
      exact hh0_ne (mul_self_eq_zero.mp (by linear_combination this))
    -- Now `row 0 = 0` identically (`R a 0 j = 0` for ALL `a, j`), contradicting `him_rk`!
    have hrow0_0 : ∀ (a : Fin 3) (j : Fin 4), R a 0 j = 0 := fun a j => by
      rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
      · have h1 := hzero_cr 1 j (by decide) (0, 2) (by decide)
        have h00 : M 1 j (0, 0) = R 0 0 j := by
          fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2,
            hal.1, hbe.1, hga.1, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2]
        have h20 : M 1 j (2, 0) = R 2 0 j := by
          fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four, 
            hal.1, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2]
        have h02 : M 1 j (0, 2) = 0 := by
          fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2,
            hal.2.2, hbe.1, hga.1, hgauge.1,
            hgauge.2.2.2.1, hgauge.2.2.2.2.2, show R 2 1 1 = 0 from hd2, show R 0 2 2 = 0 from hg0,
            show R 2 1 2 = 0 from he2, show R 2 1 3 = 0 from hf2]
        have hm32_02 : M 3 2 (0, 2) = 0 := by
          simp [M, Matrix.mul_apply, Fin.sum_univ_four, 
            (hhess 2).2.1, (hhess 2).2.2, hga.1, hga.2.2, show R 0 2 2 = 0 from hg0]
        have hm33_02 : M 3 3 (0, 2) = h0 := by
          simp [M, Matrix.mul_apply, Fin.sum_univ_four, 
            (hhess 2).2.1, (hhess 2).2.2, hga.2.2, hgauge.2.2.1, h0]
        rw [h00, h20, h02, hm32_02, hm33_02] at h1
        have hmul : t0 * h0 * R 0 0 j = 0 := by linear_combination -h1
        exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero ht0 hh0_ne)
      · have h1 := hzero_cr 1 j (by decide) (1, 0) (by decide)
        have h10 : M 1 j (1, 0) = R 1 0 j := by
          fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four, 
            hal.1, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2]
        have hm32_10 : M 3 2 (1, 0) = 0 := by
          simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, hga.1, hga.2.1]
        have hm33_10 : M 3 3 (1, 0) = 0 := by
          simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, hga.1, show R 1 3 3 = 0 from ht1]
        rw [h10, hm32_10, hm33_10] at h1
        exact (mul_eq_zero.mp (by linear_combination h1)).resolve_left (pow_ne_zero 3 ht0)
      · have hR0j : R 0 0 j = 0 := by
          have h1 := hzero_cr 1 j (by decide) (0, 2) (by decide)
          have h00 : M 1 j (0, 0) = R 0 0 j := by
            fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2,
              hal.1, hbe.1, hga.1, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2]
          have h02 : M 1 j (0, 2) = 0 := by
            fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2,
              hal.2.2, hbe.1, hga.1, hgauge.1,
              hgauge.2.2.2.1, hgauge.2.2.2.2.2, show R 2 1 1 = 0 from hd2, show R 0 2 2 = 0 from hg0,
              show R 2 1 2 = 0 from he2, show R 2 1 3 = 0 from hf2]
          have hm32_02 : M 3 2 (0, 2) = 0 := by
            simp [M, Matrix.mul_apply, Fin.sum_univ_four, 
              (hhess 2).2.1, (hhess 2).2.2, hga.1, hga.2.2, show R 0 2 2 = 0 from hg0]
          have hm33_02 : M 3 3 (0, 2) = h0 := by
            simp [M, Matrix.mul_apply, Fin.sum_univ_four, 
              (hhess 2).2.1, (hhess 2).2.2, hga.2.2, hgauge.2.2.1, h0]
          rw [h00, h02, hm32_02, hm33_02] at h1
          exact (mul_eq_zero.mp (show t0 * h0 * R 0 0 j = 0 by linear_combination -h1)).resolve_left (mul_ne_zero ht0 hh0_ne)
        have h1 := hzero_cr 1 j (by decide) (2, 2) (by decide)
        have h00 : M 1 j (0, 0) = 0 := by
          fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2,
            hal.1, hbe.1, hga.1, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2] <;> exact hR0j
        have h20 : M 1 j (2, 0) = R 2 0 j := by
          fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four, 
            hal.1, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2]
        have h22 : M 1 j (2, 2) = 0 := by
          fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
            hal.2.2, hbe.2.2, hga.2.2, hgauge.2.2.1, show R 2 1 1 = 0 from hd2, show R 2 1 2 = 0 from he2, show R 2 1 3 = 0 from hf2]
        have hm32_22 : M 3 2 (2, 2) = g2 := by
          simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).2.1, (hhess 2).2.2, hga.2.2, hgauge.2.2.1, g2]
        rw [h00, h20, h22, hm32_22] at h1
        exact (mul_eq_zero.mp (show t0 ^ 2 * g2 * R 2 0 j = 0 by linear_combination -h1)).resolve_left (mul_ne_zero (pow_ne_zero 2 ht0) hg2_ne)
    have hc0 := him_rk ![1, 0, 0, 0] fun a j => by simp [Fin.sum_univ_four, hrow0_0 a j]
    exact one_ne_zero (congr_fun hc0 0)

/-- Helper (extracted from `hessenberg_nf1_ff`): `t0 = t1 = g2 = 0, h0 ≠ 0` closure. -/
private lemma hessenberg_nf1_h0_ne_ff
    (h : TwoQuditOp 3) (hdimK : Module.finrank ℂ (opKerQ h) = 4)
    (R : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ)
    (hM_mem : ∀ (i : Fin 4), i ≠ 0 → ∀ (j : Fin 4), (fun p : Fin 3 × Fin 3 => (R p.2 * R p.1) i j) ∈ opKerQ h)
    (him_rk : ∀ c : Fin 4 → ℂ, (∀ a : Fin 3, ∀ j : Fin 4, ∑ i : Fin 4, c i * R a i j = 0) → c = 0)
    (hhess : ∀ a : Fin 3, R a 2 0 = 0 ∧ R a 3 0 = 0 ∧ R a 3 1 = 0)
    (hal : R 0 1 0 = 1 ∧ R 1 1 0 = 0 ∧ R 2 1 0 = 0)
    (hbe : R 0 2 1 = 0 ∧ R 1 2 1 = 1 ∧ R 2 2 1 = 0)
    (hga : R 0 3 2 = 0 ∧ R 1 3 2 = 0 ∧ R 2 3 2 = 1)
    (hgauge : R 0 1 1 = 0 ∧ R 1 2 2 = 0 ∧ R 2 3 3 = 0 ∧ R 0 1 2 = 0 ∧ R 1 2 3 = 0 ∧ R 0 1 3 = 0)
    (hE01 : (fun p : Fin 3 × Fin 3 => if p = (0, 1) then (1 : ℂ) else 0) ∈ opKerQ h)
    (hE12 : (fun p : Fin 3 × Fin 3 => if p = (1, 2) then (1 : ℂ) else 0) ∈ opKerQ h)
    (hd2 : R 2 1 1 = 0) (hg0 : R 0 2 2 = 0) (hd1 : R 1 1 1 = 0)
    (ht1 : R 1 3 3 = 0) (ht0 : R 0 3 3 = 0) (hg2 : R 2 2 2 = 0) (hh0 : R 0 2 3 ≠ 0) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  let M : Fin 4 → Fin 4 → TwoQudit 3 := fun i j p => (R p.2 * R p.1) i j
  let E01 : TwoQudit 3 := fun p => if p = (0, 1) then 1 else 0
  let E12 : TwoQudit 3 := fun p => if p = (1, 2) then 1 else 0
  let p0 := R 0 0 0; let p1 := R 1 0 0; let p2 := R 2 0 0
  let q0 := R 0 0 1; let q1 := R 1 0 1; let q2 := R 2 0 1
  let r0 := R 0 0 2; let r1 := R 1 0 2; let r2 := R 2 0 2
  let s0 := R 0 0 3; let s1 := R 1 0 3; let s2 := R 2 0 3
  let d1 := R 1 1 1; let d2 := R 2 1 1
  let e1 := R 1 1 2; let e2 := R 2 1 2
  let f1 := R 1 1 3; let f2 := R 2 1 3
  let g0 := R 0 2 2; let g2 := R 2 2 2
  let h0 := R 0 2 3; let h2 := R 2 2 3
  let t0 := R 0 3 3; let t1 := R 1 3 3
  have hcram := fun Ma Mb X hMa hMb hX p q r hp hq hr =>
    cramer2_nf1 (opKerQ h) hdimK hE01 hE12 Ma Mb X hMa hMb hX p q r hp hq hr
  have hzero_cr : ∀ (i j : Fin 4) (hi : i ≠ 0) (r : Fin 3 × Fin 3) (hr : r ≠ (0, 1) ∧ r ≠ (1, 2)),
      h0 ^ 2 * M i j r = h0 * M i j (0, 2) * M 3 3 r + h0 * M i j (2, 0) * M 2 2 r := fun i j hi r hr => by
    have h1 := hcram (M 3 3) (M 2 2) (M i j) (hM_mem 3 (by decide) 3) (hM_mem 2 (by decide) 2) (hM_mem i hi j)
      (0, 2) (2, 0) r (by decide) (by decide) hr
    have h33_02 : M 3 3 (0, 2) = h0 := by
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).2.1, (hhess 2).2.2, hga.2.2, hgauge.2.2.1, h0]
    have h33_20 : M 3 3 (2, 0) = 0 := by
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, hga.1, hgauge.2.2.1]
    have h22_02 : M 2 2 (0, 2) = 0 := by
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, 
        (hhess 2).1, hbe.2.2, show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2, hga.1]
    have h22_20 : M 2 2 (2, 0) = h0 := by
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, 
        hbe.1, hga.2.2, show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2, h0]
    rw [h33_02, h33_20, h22_02, h22_20] at h1; linear_combination h1
  by_cases he2h2 : e2 = 0 ∧ h2 = 0
  · -- `e2 = h2 = 0` ⇒ `E01, E12, E02, e1*E11 + h0*E20 ∈ K`!
    have hE02 : (fun p : Fin 3 × Fin 3 => if p = (0, 2) then (1 : ℂ) else 0) ∈ opKerQ h := by
      have heq : (fun p : Fin 3 × Fin 3 => if p = (0, 2) then (1 : ℂ) else 0) = h0⁻¹ • M 3 3 := by
        ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
          simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2,
            (hhess 1).2.1, (hhess 1).2.2, (hhess 2).2.1, (hhess 2).2.2,
            hga.1, hga.2.1, hga.2.2, hgauge.2.2.1, hgauge.2.2.2.2.1,
            show R 0 3 3 = 0 from ht0, show R 1 3 3 = 0 from ht1, show R 2 2 3 = 0 from he2h2.2,
            show R 0 2 3 = h0 from rfl, inv_mul_cancel₀ (show h0 ≠ 0 from hh0)]
      rw [heq]; exact (opKerQ h).smul_mem _ (hM_mem 3 (by decide) 3)
    have h11_20 : (fun p : Fin 3 × Fin 3 => (if p = (1, 1) then e1 else 0) + (if p = (2, 0) then h0 else 0)) ∈ opKerQ h := by
      have heq : M 2 2 = (fun p : Fin 3 × Fin 3 => (if p = (1, 1) then e1 else 0) + (if p = (2, 0) then h0 else 0)) := by
        ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
          simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 1).1, (hhess 2).1,
            hbe.1, hbe.2.1, hbe.2.2, hga.1, hga.2.1, hga.2.2, hgauge.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.1,
            show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2, show R 2 1 2 = 0 from he2h2.1,
            show R 2 2 3 = 0 from he2h2.2, show R 1 1 2 = e1 from rfl, show R 0 2 3 = h0 from rfl]
      rw [← heq]; exact hM_mem 2 (by decide) 2
    by_cases he1 : e1 = 0
    · -- `E01, E12, E20 ∈ K` → period-3 product state!
      have hE20 : tensorVecQ (Pi.single 2 1) (Pi.single 0 1) ∈ opKerQ h := by
        have heq : tensorVecQ (Pi.single 2 1) (Pi.single 0 1) =
            h0⁻¹ • (fun p : Fin 3 × Fin 3 => (if p = (1, 1) then e1 else 0) + (if p = (2, 0) then h0 else 0)) := by
          ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [tensorVecQ, he1, inv_mul_cancel₀ (show h0 ≠ 0 from hh0)]
        rw [heq]; exact (opKerQ h).smul_mem _ h11_20
      have h01' : tensorVecQ (Pi.single 0 1) (Pi.single 1 1) ∈ opKerQ h := by
        convert hE01 using 1; ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [tensorVecQ]
      have h12' : tensorVecQ (Pi.single 1 1) (Pi.single 2 1) ∈ opKerQ h := by
        convert hE12 using 1; ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [tensorVecQ]
      exact period3_prodState_imp_ff (fun h0 => by have := congr_fun h0 0; simp at this)
        (fun h0 => by have := congr_fun h0 1; simp at this) (fun h0 => by have := congr_fun h0 2; simp at this)
        h01' h12' hE20
    · exact tiMPS_bond2_nf1_c1_ff h e1 h0 he1 hE01 hE12 hE02 h11_20
  · -- `e2 ≠ 0 ∨ h2 ≠ 0` ⇒ `f1 = f2 = 0` AND `row 0 = 0`, contradicting `him_rk`!
    exfalso
    have hf1 : f1 = 0 := by
      have h1 := hzero_cr 2 3 (by decide) (1, 1) (by decide)
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 1).1, (hhess 2).1,
        hbe.1, hbe.2.1, hbe.2.2, hga.2.1, hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.2.1, hgauge.2.2.2.2.2,
        show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2, show R 0 3 3 = 0 from ht0, show R 1 3 3 = 0 from ht1] at h1
      exact h1.resolve_left hh0
    have hf2 : f2 = 0 := by
      have h1 := hzero_cr 2 3 (by decide) (2, 1) (by decide)
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 1).1, (hhess 2).1,
        hbe.1, hbe.2.1, hbe.2.2, hga.2.1, hga.2.2, hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.2.1, hgauge.2.2.2.2.2,
        show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2, show R 0 3 3 = 0 from ht0, show R 1 3 3 = 0 from ht1] at h1
      exact h1.resolve_left hh0
    have hrow0_0 : ∀ (a : Fin 3) (j : Fin 4), R a 0 j = 0 := fun a j => by
      rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
      · have h1 := hzero_cr 1 j (by decide) (0, 0) (by decide)
        have h00 : M 1 j (0, 0) = R 0 0 j := by
          fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2,
            hal.1, hbe.1, hga.1, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2]
        have h33 : M 3 3 (0, 0) = 0 := by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, hga.1, show R 0 3 3 = 0 from ht0]
        have h22 : M 2 2 (0, 0) = 0 := by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, hbe.1, hga.1, show R 0 2 2 = 0 from hg0]
        rw [h00, h33, h22] at h1
        exact (mul_eq_zero.mp (by linear_combination h1)).resolve_left (pow_ne_zero 2 hh0)
      · have h1 := hzero_cr 1 j (by decide) (1, 0) (by decide)
        have h10 : M 1 j (1, 0) = R 1 0 j := by
          fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four, 
            hal.1, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2]
        have h33 : M 3 3 (1, 0) = 0 := by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, hga.1, show R 1 3 3 = 0 from ht1]
        have h22 : M 2 2 (1, 0) = 0 := by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, hbe.1, hga.2.1, show R 0 2 2 = 0 from hg0]
        rw [h10, h33, h22] at h1
        exact (mul_eq_zero.mp (by linear_combination h1)).resolve_left (pow_ne_zero 2 hh0)
      · by_cases hh2 : h2 ≠ 0
        · have h1 := hzero_cr 1 j (by decide) (2, 2) (by decide)
          have h20 : M 1 j (2, 0) = R 2 0 j := by
            fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four, 
              hal.1, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2]
          have h02 : M 1 j (0, 2) = if j = 3 then e2 * h0 else 0 := by
            fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2,
              hal.2.2, hbe.1, hga.1, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2,
              show R 2 1 1 = 0 from hd2, show R 0 2 2 = 0 from hg0, show R 0 3 3 = 0 from ht0, e2, h0]
          have h22_1j : M 1 j (2, 2) = if j = 3 then e2 * h2 else 0 := by
            fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
              hal.2.2, hbe.2.2, hga.2.2, hgauge.2.2.1, show R 2 1 1 = 0 from hd2, show R 2 2 2 = 0 from hg2,
              show R 2 1 3 = 0 from hf2, e2, h2]
          have h33_22 : M 3 3 (2, 2) = h2 := by
            simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).2.1, (hhess 2).2.2, hga.2.2, hgauge.2.2.1, h2]
          have h22_22 : M 2 2 (2, 2) = h2 := by
            simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).1, hbe.2.2, hga.2.2, show R 2 2 2 = 0 from hg2, h2]
          rw [h20, h02, h22_1j, h33_22, h22_22] at h1
          have hmul : h0 * h2 * R 2 0 j = 0 := by
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
              simp only [Fin.reduceEq, ite_false, ite_true, mul_zero, zero_mul, zero_add] at h1 <;>
              linear_combination -h1
          exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hh0 hh2)
        · push Not at hh2
          have he2 : e2 ≠ 0 := fun h0' => he2h2 ⟨h0', hh2⟩
          have h1 := hzero_cr 1 j (by decide) (2, 1) (by decide)
          have h20 : M 1 j (2, 0) = R 2 0 j := by
            fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four, 
              hal.1, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2]
          have h21_1j : M 1 j (2, 1) = 0 := by
            fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four, 
              (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2, hal.2.1, hbe.2.2, hga.2.2, hgauge.2.2.1,
              show R 1 1 1 = 0 from hd1, show R 2 1 1 = 0 from hd2, show R 2 2 2 = 0 from hg2,
              show R 1 1 3 = 0 from hf1, show R 2 2 3 = 0 from hh2]
          have h33_21 : M 3 3 (2, 1) = 0 := by
            simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 1).2.1, (hhess 1).2.2, hga.2.1, hgauge.2.2.1]
          have h22_21 : M 2 2 (2, 1) = e2 := by
            simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 1).1, hbe.2.1, hga.2.2, hgauge.2.1, hgauge.2.2.2.2.1, e2]
          rw [h20, h21_1j, h33_21, h22_21] at h1
          exact (mul_eq_zero.mp (show h0 * e2 * R 2 0 j = 0 by linear_combination -h1)).resolve_left (mul_ne_zero hh0 he2)
    have hc0 := him_rk ![1, 0, 0, 0] fun a j => by simp [Fin.sum_univ_four, hrow0_0 a j]
    exact one_ne_zero (congr_fun hc0 0)

/-- Helper (extracted from `hessenberg_nf1_ff`): Subcase C2c (`d = e = f = g = h = t = 0`). -/
private lemma hessenberg_nf1_c2c_ff (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 4)
    (hdim3 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3))
    (h6 : IsFF1DOpenQ h 6)
    (R : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) (w : Fin 4 → ℂ)
    (hM_mem : ∀ (i : Fin 4), i ≠ 0 → ∀ (j : Fin 4), (fun p : Fin 3 × Fin 3 => (R p.2 * R p.1) i j) ∈ opKerQ h)
    (hK_mem : ∀ i : Fin 4, (fun p : Fin 3 × Fin 3 => ((R p.2 * R p.1) *ᵥ w) i) ∈ opKerQ h)
    (hK_li : LinearIndependent ℂ (fun i : Fin 4 => (fun p : Fin 3 × Fin 3 => ((R p.2 * R p.1) *ᵥ w) i)))
    (hhess : ∀ a : Fin 3, R a 2 0 = 0 ∧ R a 3 0 = 0 ∧ R a 3 1 = 0)
    (hal : R 0 1 0 = 1 ∧ R 1 1 0 = 0 ∧ R 2 1 0 = 0)
    (hbe : R 0 2 1 = 0 ∧ R 1 2 1 = 1 ∧ R 2 2 1 = 0)
    (hga : R 0 3 2 = 0 ∧ R 1 3 2 = 0 ∧ R 2 3 2 = 1)
    (hgauge : R 0 1 1 = 0 ∧ R 1 2 2 = 0 ∧ R 2 3 3 = 0 ∧ R 0 1 2 = 0 ∧ R 1 2 3 = 0 ∧ R 0 1 3 = 0)
    (hE01 : (fun p : Fin 3 × Fin 3 => if p = (0, 1) then (1 : ℂ) else 0) ∈ opKerQ h)
    (hE12 : (fun p : Fin 3 × Fin 3 => if p = (1, 2) then (1 : ℂ) else 0) ∈ opKerQ h)
    (hd1 : R 1 1 1 = 0) (hd2 : R 2 1 1 = 0) (he1 : R 1 1 2 = 0) (he2 : R 2 1 2 = 0)
    (hf1 : R 1 1 3 = 0) (hf2 : R 2 1 3 = 0) (hg0 : R 0 2 2 = 0) (hg2 : R 2 2 2 = 0)
    (hh0 : R 0 2 3 = 0) (hh2 : R 2 2 3 = 0) (ht0 : R 0 3 3 = 0) (ht1 : R 1 3 3 = 0) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  let M (i j : Fin 4) : TwoQudit 3 := fun p => (R p.2 * R p.1) i j
  let Kv (i : Fin 4) : TwoQudit 3 := fun p => ((R p.2 * R p.1) *ᵥ w) i
  change LinearIndependent ℂ Kv at hK_li
  let E01 : TwoQudit 3 := fun p => if p = (0, 1) then 1 else 0
  let E12 : TwoQudit 3 := fun p => if p = (1, 2) then 1 else 0
  let colR (j : Fin 4) : Qudit 3 := fun a => R a 0 j
  have hcolR_mem : ∀ j : Fin 4, tensorVecQ (colR j) (Pi.single 0 1) ∈ opKerQ h := fun j => by
    have heq : tensorVecQ (colR j) (Pi.single 0 1) = M 1 j := by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
        simp [tensorVecQ, colR, M, Matrix.mul_apply, Fin.sum_univ_four,
          hal.1, hal.2.1, hal.2.2, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2,
          show R 1 1 1 = 0 from hd1, show R 2 1 1 = 0 from hd2, show R 1 1 2 = 0 from he1, show R 2 1 2 = 0 from he2,
          show R 1 1 3 = 0 from hf1, show R 2 1 3 = 0 from hf2]
    rw [heq]; exact hM_mem 1 (by decide) j
  let Ucol0 : Submodule ℂ (Qudit 3) := Submodule.span ℂ (Set.range colR)
  have hUcol_mem : ∀ x ∈ Ucol0, tensorVecQ x (Pi.single 0 1) ∈ opKerQ h := by
    intro x hx; refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩; exact hcolR_mem j
    · have : tensorVecQ (0 : Qudit 3) (Pi.single 0 1) = 0 := by ext p; simp [tensorVecQ]
      rw [this]; exact (opKerQ h).zero_mem
    · intro x₁ x₂ _ _ h1 h2
      have : tensorVecQ (x₁ + x₂) (Pi.single 0 1) = tensorVecQ x₁ (Pi.single 0 1) + tensorVecQ x₂ (Pi.single 0 1) := by
        ext p; simp [tensorVecQ, add_mul]
      rw [this]; exact (opKerQ h).add_mem h1 h2
    · intro α x₁ _ h1
      have : tensorVecQ (α • x₁) (Pi.single 0 1) = α • tensorVecQ x₁ (Pi.single 0 1) := by ext p; simp [tensorVecQ]; ring
      rw [this]; exact (opKerQ h).smul_mem α h1
  let u : Qudit 3 := fun a => ∑ j : Fin 4, R a 0 j * w j
  have hu_in : u ∈ Ucol0 := by
    have heq : u = ∑ j : Fin 4, w j • colR j := by ext a; simp [u, colR, Finset.sum_apply, mul_comm]
    rw [heq]; exact Submodule.sum_mem _ fun j _ => Ucol0.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
  have hK1_eq : Kv 1 = tensorVecQ u (Pi.single 0 1) := by
    ext ⟨a, b⟩; fin_cases b <;>
      simp [Kv, u, tensorVecQ, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_four,
        hal.1, hal.2.1, hal.2.2, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2,
        show R 1 1 1 = 0 from hd1, show R 2 1 1 = 0 from hd2, show R 1 1 2 = 0 from he1, show R 2 1 2 = 0 from he2,
        show R 1 1 3 = 0 from hf1, show R 2 1 3 = 0 from hf2]
  have hu_ne : u ≠ 0 := fun h0 => one_ne_zero (Fintype.linearIndependent_iff.mp hK_li ![0, 1, 0, 0] (by
    ext p; simp [Fin.sum_univ_four, hK1_eq, h0, tensorVecQ]) 1)
  have hK2_eq : Kv 2 = w 0 • E01 := by
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
      simp [Kv, E01, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_four,
        (hhess 0).1, (hhess 1).1, (hhess 2).1, hal.1, hal.2.1, hal.2.2, hbe.1, hbe.2.1, hbe.2.2,
        hgauge.1, hgauge.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.1, hgauge.2.2.2.2.2,
        show R 1 1 1 = 0 from hd1, show R 2 1 1 = 0 from hd2, show R 1 1 2 = 0 from he1, show R 2 1 2 = 0 from he2,
        show R 1 1 3 = 0 from hf1, show R 2 1 3 = 0 from hf2, show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2,
        show R 0 2 3 = 0 from hh0, show R 2 2 3 = 0 from hh2]
  have hK3_eq : Kv 3 = w 1 • E12 := by
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
      simp [Kv, E12, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_four,
        (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2, (hhess 1).1, (hhess 1).2.1, (hhess 1).2.2,
        (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
        hbe.1, hbe.2.1, hbe.2.2, hga.1, hga.2.1, hga.2.2, hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.2.1,
        show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2, show R 0 2 3 = 0 from hh0, show R 2 2 3 = 0 from hh2,
        show R 0 3 3 = 0 from ht0, show R 1 3 3 = 0 from ht1]
  have hw0_ne : w 0 ≠ 0 := fun h0 => one_ne_zero (Fintype.linearIndependent_iff.mp hK_li ![0, 0, 1, 0] (by
    ext p; simp [Fin.sum_univ_four, hK2_eq, h0]) 2)
  have hw1_ne : w 1 ≠ 0 := fun h0 => one_ne_zero (Fintype.linearIndependent_iff.mp hK_li ![0, 0, 0, 1] (by
    ext p; simp [Fin.sum_univ_four, hK3_eq, h0]) 3)
  by_cases hU1 : Module.finrank ℂ Ucol0 = 1
  · have hU_eq : Ucol0 = Submodule.span ℂ {u} := by
      refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_in)) ?_).symm
      rw [finrank_span_singleton hu_ne, hU1]
    have hcol_sc : ∀ j : Fin 4, ∃ lam : ℂ, colR j = lam • u := fun j => by
      have hm : colR j ∈ Submodule.span ℂ {u} := hU_eq ▸ Submodule.subset_span ⟨j, rfl⟩
      rw [Submodule.mem_span_singleton] at hm; rcases hm with ⟨lam, hlam⟩; exact ⟨lam, hlam.symm⟩
    choose lam hlam using hcol_sc
    let v : Qudit 3 := lam 0 • u + (w 0 * lam 1) • Pi.single 0 1 + (w 1 * lam 2) • Pi.single 1 1 + (w 2 * lam 3) • Pi.single 2 1
    have hK0_vu : Kv 0 = tensorVecQ v u := by
      ext ⟨a, b⟩
      have hlam_eq : ∀ j : Fin 4, R b 0 j = lam j * u b := fun j => congr_fun (hlam j) b
      have hRa0 : (R a *ᵥ w) 0 = u a := rfl
      have hRa1 : (R a *ᵥ w) 1 = if a = 0 then w 0 else 0 := by
        fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hal.1, hal.2.1, hal.2.2,
          hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2, show R 1 1 1 = 0 from hd1, show R 2 1 1 = 0 from hd2,
          show R 1 1 2 = 0 from he1, show R 2 1 2 = 0 from he2, show R 1 1 3 = 0 from hf1, show R 2 1 3 = 0 from hf2]
      have hRa2 : (R a *ᵥ w) 2 = if a = 1 then w 1 else 0 := by
        fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, (hhess 0).1, (hhess 1).1, (hhess 2).1,
          hbe.1, hbe.2.1, hbe.2.2, hgauge.2.1, hgauge.2.2.2.2.1, show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2,
          show R 0 2 3 = 0 from hh0, show R 2 2 3 = 0 from hh2]
      have hRa3 : (R a *ᵥ w) 3 = if a = 2 then w 2 else 0 := by
        fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          (hhess 0).2.1, (hhess 0).2.2, (hhess 1).2.1, (hhess 1).2.2, (hhess 2).2.1, (hhess 2).2.2,
          hga.1, hga.2.1, hga.2.2, hgauge.2.2.1, show R 0 3 3 = 0 from ht0, show R 1 3 3 = 0 from ht1]
      have hstep : Kv 0 (a, b) = (R b *ᵥ (R a *ᵥ w)) 0 := by
        rw [show Kv 0 (a, b) = ((R b * R a) *ᵥ w) 0 from rfl, ← Matrix.mulVec_mulVec]
      rw [hstep]
      change ∑ k : Fin 4, R b 0 k * (R a *ᵥ w) k = tensorVecQ v u (a, b)
      rw [Fin.sum_univ_four, hRa0, hRa1, hRa2, hRa3]
      simp only [hlam_eq 0, hlam_eq 1, hlam_eq 2, hlam_eq 3, v, tensorVecQ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      fin_cases a <;> simp <;> ring
    have hv_ne : v ≠ 0 := fun h0 => one_ne_zero (Fintype.linearIndependent_iff.mp hK_li ![1, 0, 0, 0] (by
      ext p; simp [Fin.sum_univ_four, hK0_vu, h0, tensorVecQ]) 0)
    have hK_eq : opKerQ h = Submodule.span ℂ ({E01, E12, tensorVecQ u (Pi.single 0 1), tensorVecQ v u} : Set (TwoQudit 3)) := by
      have hKv_sp : Submodule.span ℂ (Set.range Kv) = opKerQ h :=
        Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hK_mem i))
          (by rw [finrank_span_eq_card hK_li, hdimK]; simp)
      rw [← hKv_sp]; apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
        · rw [hK0_vu]; exact Submodule.subset_span (Or.inr (Or.inr (Or.inr rfl)))
        · rw [hK1_eq]; exact Submodule.subset_span (Or.inr (Or.inr (Or.inl rfl)))
        · rw [hK2_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))
        · rw [hK3_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inl rfl)))
      · rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl | rfl)
        · have : E01 = (w 0)⁻¹ • Kv 2 := by rw [hK2_eq, smul_smul, inv_mul_cancel₀ hw0_ne, one_smul]
          rw [this]; exact (Submodule.span ℂ (Set.range Kv)).smul_mem _ (Submodule.subset_span ⟨2, rfl⟩)
        · have : E12 = (w 1)⁻¹ • Kv 3 := by rw [hK3_eq, smul_smul, inv_mul_cancel₀ hw1_ne, one_smul]
          rw [this]; exact (Submodule.span ℂ (Set.range Kv)).smul_mem _ (Submodule.subset_span ⟨3, rfl⟩)
        · rw [← hK1_eq]; exact Submodule.subset_span ⟨1, rfl⟩
        · rw [← hK0_vu]; exact Submodule.subset_span ⟨0, rfl⟩
    exact nf1_c2c_uv_ff h hdimK hdim3 h6 u v hu_ne hv_ne hK_eq
  · have hU_pos : 1 ≤ Module.finrank ℂ Ucol0 := by
      have h1 := Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_in))
      rwa [finrank_span_singleton hu_ne] at h1
    have hU_ge2 : 2 ≤ Module.finrank ℂ Ucol0 := by omega
    by_cases he0_in : Pi.single (0 : Fin 3) (1 : ℂ) ∈ Ucol0
    · exact (prodStateQ_ff_all_geometries h ⟨Pi.single 0 1, fun h0 => by have := congr_fun h0 0; simp at this, hUcol_mem _ he0_in⟩).1
    by_cases he1_in : Pi.single (1 : Fin 3) (1 : ℂ) ∈ Ucol0
    · have h01' : tensorVecQ (Pi.single 0 1) (Pi.single 1 1) ∈ opKerQ h := by
        convert hE01 using 1; ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [tensorVecQ]
      exact period2_prodState_imp_ff (fun h0 => by have := congr_fun h0 0; simp at this)
        (fun h0 => by have := congr_fun h0 1; simp at this) h01' (hUcol_mem _ he1_in)
    by_cases he2_in : Pi.single (2 : Fin 3) (1 : ℂ) ∈ Ucol0
    · have h01' : tensorVecQ (Pi.single 0 1) (Pi.single 1 1) ∈ opKerQ h := by
        convert hE01 using 1; ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [tensorVecQ]
      have h12' : tensorVecQ (Pi.single 1 1) (Pi.single 2 1) ∈ opKerQ h := by
        convert hE12 using 1; ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [tensorVecQ]
      exact period3_prodState_imp_ff (fun h0 => by have := congr_fun h0 0; simp at this)
        (fun h0 => by have := congr_fun h0 1; simp at this) (fun h0 => by have := congr_fun h0 2; simp at this)
        h01' h12' (hUcol_mem _ he2_in)
    exfalso
    have hU_dim2 : Module.finrank ℂ Ucol0 = 2 := by
      have hlt : Module.finrank ℂ Ucol0 < 3 := by
        have hne : Ucol0 ≠ ⊤ := fun htop => he0_in (htop.symm ▸ trivial)
        have h1 := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne); simpa using h1
      omega
    let evU : (Fin 3 → ℂ) →ₗ[ℂ] (Ucol0 →ₗ[ℂ] ℂ) :=
      { toFun := fun c =>
          { toFun := fun x => c ⬝ᵥ x.val
            map_add' := fun _ _ => dotProduct_add _ _ _
            map_smul' := fun _ _ => dotProduct_smul _ _ _ }
        map_add' := fun _ _ => LinearMap.ext fun _ => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_dotProduct]
        map_smul' := fun _ _ => LinearMap.ext fun _ => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, smul_dotProduct] }
    have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker evU) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker evU
      have hrg : Module.finrank ℂ (LinearMap.range evU) ≤ 2 := by
        have h1 := Submodule.finrank_le (LinearMap.range evU)
        rw [Module.finrank_linearMap, Module.finrank_self, mul_one, hU_dim2] at h1; exact h1
      simp at hrn; omega
    rw [Module.finrank_pos_iff] at hker_pos
    obtain ⟨⟨c, hcU⟩, hc_ne'⟩ := exists_ne (0 : LinearMap.ker evU)
    have hc_ne : c ≠ 0 := fun h0 => hc_ne' (Subtype.ext h0)
    have hc_kill : ∀ x ∈ Ucol0, c 0 * x 0 + c 1 * x 1 + c 2 * x 2 = 0 := fun x hx => by
      have := LinearMap.congr_fun hcU ⟨x, hx⟩; simpa [evU, dotProduct, Fin.sum_univ_three] using this
    have hc_nz : ∀ k : Fin 3, c k ≠ 0 := fun k hk => by
      let cFun : Qudit 3 →ₗ[ℂ] ℂ :=
        { toFun := fun x => c ⬝ᵥ x, map_add' := fun _ _ => dotProduct_add _ _ _, map_smul' := fun _ _ => dotProduct_smul _ _ _ }
      have hsurj : Function.Surjective cFun := by
        have hex : ∃ j : Fin 3, c j ≠ 0 := by by_contra h0; push Not at h0; exact hc_ne (funext h0)
        rcases hex with ⟨j, hj⟩; intro α; refine ⟨(α * (c j)⁻¹) • Pi.single j 1, ?_⟩
        simp [cFun, dotProduct, Pi.single_apply]; field_simp [hj]
      have hker_dim : Module.finrank ℂ (LinearMap.ker cFun) = 2 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker cFun
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn; simp at hrn; omega
      have hU_eq_ker : Ucol0 = LinearMap.ker cFun :=
        Submodule.eq_of_le_of_finrank_eq (fun x hx => by
          change c ⬝ᵥ x = 0; simpa [dotProduct, Fin.sum_univ_three] using hc_kill x hx) (by rw [hU_dim2, hker_dim])
      have hek_in : Pi.single k (1 : ℂ) ∈ Ucol0 := by
        rw [hU_eq_ker, LinearMap.mem_ker]; simp [cFun, dotProduct, Pi.single_apply, hk]
      fin_cases k; exact he0_in hek_in; exact he1_in hek_in; exact he2_in hek_in
    let bU : Module.Basis (Fin 2) ℂ Ucol0 := Module.finBasisOfFinrankEq ℂ Ucol0 hU_dim2
    let Sp4 : Submodule ℂ (TwoQudit 3) :=
      Submodule.span ℂ {E01, E12, tensorVecQ (bU 0).val (Pi.single 0 1), tensorVecQ (bU 1).val (Pi.single 0 1)}
    have hli4 : LinearIndependent ℂ ![E01, E12, tensorVecQ (bU 0).val (Pi.single 0 1), tensorVecQ (bU 1).val (Pi.single 0 1)] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hg0 : g 0 = 0 := by simpa [Fin.sum_univ_four, E01, E12, tensorVecQ] using congr_fun hg (0, 1)
      have hg1 : g 1 = 0 := by simpa [Fin.sum_univ_four, E01, E12, tensorVecQ] using congr_fun hg (1, 2)
      have h23 : g 2 • bU 0 + g 3 • bU 1 = 0 := Subtype.ext (by
        ext a; have ha := congr_fun hg (a, 0); simpa [Fin.sum_univ_four, hg0, hg1, E01, E12, tensorVecQ] using ha)
      have h23' := Fintype.linearIndependent_iff.mp bU.linearIndependent ![g 2, g 3] (by simpa [Fin.sum_univ_two] using h23)
      intro i; fin_cases i; exact hg0; exact hg1; exact h23' 0; exact h23' 1
    have hK_eq_Sp4 : opKerQ h = Sp4 := by
      have hle : Sp4 ≤ opKerQ h := by
        rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl | rfl)
        · exact hE01
        · exact hE12
        · exact hUcol_mem _ (bU 0).2
        · exact hUcol_mem _ (bU 1).2
      refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
      have hset : Sp4 = Submodule.span ℂ (Set.range ![E01, E12, tensorVecQ (bU 0).val (Pi.single 0 1), tensorVecQ (bU 1).val (Pi.single 0 1)]) := by
        dsimp only [Sp4]; congr 1; exact range_vec4_ex _ _ _ _
      rw [hset, finrank_span_eq_card hli4, hdimK]; simp
    refine ucol0_dim2_not_ff6 h (c 0) (c 1) (c 2) (hc_nz 0) (hc_nz 1) (hc_nz 2) (fun X hX => ?_) h6
    rw [hK_eq_Sp4] at hX
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
    · rintro _ (rfl | rfl | rfl | rfl)
      · simp [E01]
      · simp [E12]
      · refine ⟨by simp [tensorVecQ], by simp [tensorVecQ], by simp [tensorVecQ], by simp [tensorVecQ], ?_⟩
        simpa [tensorVecQ] using hc_kill _ (bU 0).2
      · refine ⟨by simp [tensorVecQ], by simp [tensorVecQ], by simp [tensorVecQ], by simp [tensorVecQ], ?_⟩
        simpa [tensorVecQ] using hc_kill _ (bU 1).2
    · simp
    · rintro _ _ _ _ ⟨a1,a2,a3,a4,a5⟩ ⟨b1,b2,b3,b4,b5⟩
      exact ⟨by simp [a1,b1], by simp [a2,b2], by simp [a3,b3], by simp [a4,b4], by simp only [Pi.add_apply]; linear_combination a5 + b5⟩
    · rintro α _ _ ⟨a1,a2,a3,a4,a5⟩
      exact ⟨by simp [a1], by simp [a2], by simp [a3], by simp [a4], by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination α * a5⟩

/-- **Hessenberg NF1 Closure (`α = e₀, β = e₁, γ = e₂`, gauge `d₀ = g₁ = t₂ = e₀ = h₁ = f₀ = 0`)**:
    Closes ALL NF1 cases of `(4, 4, 3, 2, 1)` unconditionally over `ℂ`! -/
private lemma hessenberg_nf1_ff (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 4)
    (hdim3 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3))
    (h6 : IsFF1DOpenQ h 6)
    (R : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) (w : Fin 4 → ℂ)
    (hM_mem : ∀ (i : Fin 4), i ≠ 0 → ∀ (j : Fin 4), (fun p : Fin 3 × Fin 3 => (R p.2 * R p.1) i j) ∈ opKerQ h)
    (hK_mem : ∀ i : Fin 4, (fun p : Fin 3 × Fin 3 => ((R p.2 * R p.1) *ᵥ w) i) ∈ opKerQ h)
    (hK_li : LinearIndependent ℂ (fun i : Fin 4 => (fun p : Fin 3 × Fin 3 => ((R p.2 * R p.1) *ᵥ w) i)))
    (him_rk : ∀ c : Fin 4 → ℂ, (∀ a : Fin 3, ∀ j : Fin 4, ∑ i : Fin 4, c i * R a i j = 0) → c = 0)
    (hhess : ∀ a : Fin 3, R a 2 0 = 0 ∧ R a 3 0 = 0 ∧ R a 3 1 = 0)
    (hal : R 0 1 0 = 1 ∧ R 1 1 0 = 0 ∧ R 2 1 0 = 0)
    (hbe : R 0 2 1 = 0 ∧ R 1 2 1 = 1 ∧ R 2 2 1 = 0)
    (hga : R 0 3 2 = 0 ∧ R 1 3 2 = 0 ∧ R 2 3 2 = 1)
    (hgauge : R 0 1 1 = 0 ∧ R 1 2 2 = 0 ∧ R 2 3 3 = 0 ∧ R 0 1 2 = 0 ∧ R 1 2 3 = 0 ∧ R 0 1 3 = 0) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  classical
  let M (i j : Fin 4) : TwoQudit 3 := fun p => (R p.2 * R p.1) i j
  let Kv (i : Fin 4) : TwoQudit 3 := fun p => ((R p.2 * R p.1) *ᵥ w) i
  change LinearIndependent ℂ Kv at hK_li
  -- Short names for all 24 remaining entries of `R`:
  let p0 := R 0 0 0; let p1 := R 1 0 0; let p2 := R 2 0 0
  let q0 := R 0 0 1; let q1 := R 1 0 1; let q2 := R 2 0 1
  let r0 := R 0 0 2; let r1 := R 1 0 2; let r2 := R 2 0 2
  let s0 := R 0 0 3; let s1 := R 1 0 3; let s2 := R 2 0 3
  let d1 := R 1 1 1; let d2 := R 2 1 1
  let e1 := R 1 1 2; let e2 := R 2 1 2
  let f1 := R 1 1 3; let f2 := R 2 1 3
  let g0 := R 0 2 2; let g2 := R 2 2 2
  let h0 := R 0 2 3; let h2 := R 2 2 3
  let t0 := R 0 3 3; let t1 := R 1 3 3
  let E01 : TwoQudit 3 := fun p => if p = (0, 1) then 1 else 0
  let E12 : TwoQudit 3 := fun p => if p = (1, 2) then 1 else 0
  have hM20 : M 2 0 = E01 := by
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
      simp [M, E01, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, 
        (hhess 1).1, (hhess 1).2.1, (hhess 2).1, (hhess 2).2.1, 
        hal.1, hal.2.1, hal.2.2, hbe.1, hbe.2.1, hbe.2.2]
  have hM31 : M 3 1 = E12 := by
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
      simp [M, E12, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2,
        (hhess 1).2.1, (hhess 1).2.2, (hhess 2).2.1, (hhess 2).2.2,
        hbe.1, hbe.2.1, hbe.2.2, hga.1, hga.2.1, hga.2.2]
  have hE01 : E01 ∈ opKerQ h := hM20 ▸ hM_mem 2 (by decide) 0
  have hE12 : E12 ∈ opKerQ h := hM31 ▸ hM_mem 3 (by decide) 1
  -- Helper: instant `e_k ⊗ e_k` product state if `E_{kk} ∈ opKerQ h`!
  have hprod_e : ∀ k : Fin 3, (fun p : Fin 3 × Fin 3 => if p = (k, k) then (1 : ℂ) else 0) ∈ opKerQ h →
      ∀ L : ℕ, IsFF1DOpenQ h L := fun k hk => by
    have hten : tensorVecQ (Pi.single k 1) (Pi.single k 1) ∈ opKerQ h := by
      convert hk using 1; ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> fin_cases k <;> simp [tensorVecQ]
    exact (prodStateQ_ff_all_geometries h ⟨Pi.single k 1, fun h0 => by have := congr_fun h0 k; simp at this, hten⟩).1
  -- Helper: Cramer identity for ANY 3 elements of `opKerQ h` on 3 coords outside `{(0,1), (1,2)}`!
  have hcram := fun Ma Mb X hMa hMb hX p q r hp hq hr =>
    cramer2_nf1 (opKerQ h) hdimK hE01 hE12 Ma Mb X hMa hMb hX p q r hp hq hr
  have hdet0 : ∀ (X0 X1 X2 : TwoQudit 3), X0 ∈ opKerQ h → X1 ∈ opKerQ h → X2 ∈ opKerQ h →
      ∀ (p0' p1' p2' : Fin 3 × Fin 3),
      (p0' ≠ (0, 1) ∧ p0' ≠ (1, 2)) → (p1' ≠ (0, 1) ∧ p1' ≠ (1, 2)) → (p2' ≠ (0, 1) ∧ p2' ≠ (1, 2)) →
      (Matrix.of fun i j : Fin 3 => (![X0, X1, X2] j) (![p0', p1', p2'] i)).det = 0 :=
    fun X0 X1 X2 hX0 hX1 hX2 p0' p1' p2' hp0 hp1 hp2 => by
    have hli2 : LinearIndependent ℂ ![E01, E12] := by
      rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
      · simpa [Fin.sum_univ_two, E01, E12] using congr_fun hg (0, 1)
      · simpa [Fin.sum_univ_two, E01, E12] using congr_fun hg (1, 2)
    exact det3_eq_zero_of_dim4_two_outside (opKerQ h) hdimK E01 E12 hE01 hE12 hli2 p0' p1' p2'
      ⟨by simp [E01, hp0.1], by simp [E01, hp1.1], by simp [E01, hp2.1]⟩
      ⟨by simp [E12, hp0.2], by simp [E12, hp1.2], by simp [E12, hp2.2]⟩
      X0 X1 X2 hX0 hX1 hX2
  -- Step 1: `d2 = 0` (from `det(M10, M21, M11)` on `((0,2), (2,1), (2,2)) = d2^4`)!
  have hd2 : d2 = 0 := by
    have hd := hdet0 (M 1 0) (M 2 1) (M 1 1) (hM_mem 1 (by decide) 0) (hM_mem 2 (by decide) 1) (hM_mem 1 (by decide) 1)
      (0, 2) (2, 1) (2, 2) (by decide) (by decide) (by decide)
    rw [Matrix.det_fin_three] at hd
    simp only [Matrix.of_apply, vec3_0, vec3_1, vec3_2,
      M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2,
      (hhess 1).1, (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
      hal.1, hal.2.1, hal.2.2, hbe.1, hbe.2.1, hbe.2.2, 
      hgauge.1, hgauge.2.1, hgauge.2.2.2.2.1] at hd
    have hpow : d2 ^ 4 = 0 := by dsimp [d2]; linear_combination hd
    exact mul_self_eq_zero.mp (mul_self_eq_zero.mp (by linear_combination hpow))
  -- Step 2: `g0 = 0` (from `det(M32, M21, M22)` on `((0,2), (1,0), (0,0)) = g0^4`)!
  have hg0 : g0 = 0 := by
    have hd := hdet0 (M 3 2) (M 2 1) (M 2 2) (hM_mem 3 (by decide) 2) (hM_mem 2 (by decide) 1) (hM_mem 2 (by decide) 2)
      (0, 2) (1, 0) (0, 0) (by decide) (by decide) (by decide)
    rw [Matrix.det_fin_three] at hd
    simp only [Matrix.of_apply, vec3_0, vec3_1, vec3_2,
      M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2,
      (hhess 1).2.2, (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
      hbe.1, hbe.2.1, hbe.2.2, hga.1, hga.2.1, hga.2.2,
      hgauge.1, hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.1] at hd
    have hpow : g0 ^ 4 = 0 := by dsimp [g0]; linear_combination hd
    exact mul_self_eq_zero.mp (mul_self_eq_zero.mp (by linear_combination hpow))
  -- Step 3: `d1 = 0` (else `M 2 1 - g2 • E12 = d1 • E11 ∈ opKerQ h` → product state!)
  by_cases hd1 : d1 ≠ 0
  · refine hprod_e 1 ?_
    have heq : (fun p : Fin 3 × Fin 3 => if p = (1, 1) then (1 : ℂ) else 0) = d1⁻¹ • (M 2 1 - g2 • E12) := by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
        simp [M, E12, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.2,
          (hhess 1).1, (hhess 1).2.2, (hhess 2).1, (hhess 2).2.2,
          hbe.1, hbe.2.1, hbe.2.2, 
          hgauge.1, hgauge.2.1, hgauge.2.2.2.2.1, 
          show R 2 1 1 = 0 from hd2, show R 0 2 2 = 0 from hg0,
          show R 1 1 1 = d1 from rfl, show R 2 2 2 = g2 from rfl, inv_mul_cancel₀ hd1]
    rw [heq]; exact (opKerQ h).smul_mem _ ((opKerQ h).sub_mem (hM_mem 2 (by decide) 1) ((opKerQ h).smul_mem _ hE12))
  push Not at hd1
  -- Reusable simplifier lemma for `M i j` entries when `d1 = d2 = g0 = 0`:
  have hM_sim : ∀ (i j : Fin 4) (a b : Fin 3), M i j (a, b) = ∑ k : Fin 4, R b i k * R a k j := fun _ _ _ _ => rfl
  -- Step 4: Split on `t1 ≠ 0`!
  by_cases ht1 : t1 ≠ 0
  · exact hessenberg_nf1_t1_ne_ff h hdimK R hM_mem him_rk hhess hal hbe hga hgauge hE01 hE12 hprod_e hd2 hg0 hd1 ht1
  push Not at ht1
  -- Step 5: Split on `t0 ≠ 0`!
  by_cases ht0 : t0 ≠ 0
  · exact hessenberg_nf1_t0_ne_ff h hdimK R hM_mem him_rk hhess hal hbe hga hgauge hE01 hE12 hprod_e hd2 hg0 ht1 ht0
  push Not at ht0
  -- Step 6: `t0 = t1 = 0`! Check `g2`: `M(3,2) = g2 • E22 ∈ K`!
  by_cases hg2 : g2 ≠ 0
  · refine hprod_e 2 ?_
    have heq : (fun p : Fin 3 × Fin 3 => if p = (2, 2) then (1 : ℂ) else 0) = g2⁻¹ • M 3 2 := by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
        simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2,
          (hhess 1).2.1, (hhess 1).2.2, (hhess 2).2.1, (hhess 2).2.2,
          hga.1, hga.2.1, hga.2.2, hgauge.2.1, hgauge.2.2.1,
          show R 0 2 2 = 0 from hg0, show R 0 3 3 = 0 from ht0, show R 1 3 3 = 0 from ht1,
          show R 2 2 2 = g2 from rfl, inv_mul_cancel₀ hg2]
    rw [heq]; exact (opKerQ h).smul_mem _ (hM_mem 3 (by decide) 2)
  push Not at hg2
  -- Step 7: Split on `h0 ≠ 0`!
  by_cases hh0 : h0 ≠ 0
  · exact hessenberg_nf1_h0_ne_ff h hdimK R hM_mem him_rk hhess hal hbe hga hgauge hE01 hE12 hd2 hg0 hd1 ht1 ht0 hg2 hh0
  push Not at hh0
  -- Step 8: `h0 = 0`! Check `h2`: `M(3,3) = h2 • E22 ∈ K`!
  by_cases hh2 : h2 ≠ 0
  · refine hprod_e 2 ?_
    have heq : (fun p : Fin 3 × Fin 3 => if p = (2, 2) then (1 : ℂ) else 0) = h2⁻¹ • M 3 3 := by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
        simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2,
          (hhess 1).2.1, (hhess 1).2.2, (hhess 2).2.1, (hhess 2).2.2,
          hga.1, hga.2.1, hga.2.2, hgauge.2.2.1, hgauge.2.2.2.2.1,
          show R 0 2 3 = 0 from hh0, show R 0 3 3 = 0 from ht0, show R 1 3 3 = 0 from ht1,
          show R 2 2 3 = h2 from rfl, inv_mul_cancel₀ hh2]
    rw [heq]; exact (opKerQ h).smul_mem _ (hM_mem 3 (by decide) 3)
  push Not at hh2
  -- NOW ALL OF `d1 = d2 = g0 = g2 = h0 = h2 = t0 = t1 = t2 = 0`!!
  have hM22_val : M 2 2 = fun p => (if p = (1, 1) then e1 else 0) + (if p = (2, 1) then e2 else 0) := by
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 1).1, (hhess 2).1,
        hbe.1, hbe.2.1, hbe.2.2, hga.1, hga.2.1, hga.2.2, hgauge.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.1,
        show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2, show R 0 2 3 = 0 from hh0, show R 2 2 3 = 0 from hh2, e1, e2]
  have hM23_val : M 2 3 = fun p => (if p = (1, 1) then f1 else 0) + (if p = (2, 1) then f2 else 0) := by
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 1).1, (hhess 2).1,
        hbe.1, hbe.2.1, hbe.2.2, hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.2.1, hgauge.2.2.2.2.2,
        show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2, show R 0 2 3 = 0 from hh0, show R 2 2 3 = 0 from hh2,
        show R 0 3 3 = 0 from ht0, show R 1 3 3 = 0 from ht1, f1, f2]
  -- Check instant `E11` (prod!) or `E21` (period-2 with `E12`!):
  have hper2_21 : (fun p : Fin 3 × Fin 3 => if p = (2, 1) then (1 : ℂ) else 0) ∈ opKerQ h → ∀ L : ℕ, IsFF1DOpenQ h L := fun h21 => by
    have h12' : tensorVecQ (Pi.single 1 1) (Pi.single 2 1) ∈ opKerQ h := by
      convert hE12 using 1; ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [tensorVecQ, E12]
    have h21' : tensorVecQ (Pi.single 2 1) (Pi.single 1 1) ∈ opKerQ h := by
      convert h21 using 1; ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [tensorVecQ]
    exact period2_prodState_imp_ff (fun h0 => by have := congr_fun h0 1; simp at this)
      (fun h0 => by have := congr_fun h0 2; simp at this) h12' h21'
  by_cases hef_det : e1 * f2 - e2 * f1 ≠ 0
  · refine hprod_e 1 ?_
    have heq : (fun p : Fin 3 × Fin 3 => if p = (1, 1) then (1 : ℂ) else 0) =
        (e1 * f2 - e2 * f1)⁻¹ • (f2 • M 2 2 - e2 • M 2 3) := by
      rw [hM22_val, hM23_val]; ext ⟨a, b⟩
      rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl <;>
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Prod.mk.injEq, Fin.reduceEq, and_false,
          and_true, ite_false, ite_true, zero_add, add_zero, mul_zero, sub_zero]
      · field_simp [hef_det]
      · ring
    rw [heq]; exact (opKerQ h).smul_mem _ ((opKerQ h).sub_mem ((opKerQ h).smul_mem _ (hM_mem 2 (by decide) 2))
      ((opKerQ h).smul_mem _ (hM_mem 2 (by decide) 3)))
  by_cases he1_only : e1 ≠ 0 ∧ e2 = 0
  · refine hprod_e 1 ?_
    have heq : (fun p : Fin 3 × Fin 3 => if p = (1, 1) then (1 : ℂ) else 0) = e1⁻¹ • M 2 2 := by
      rw [hM22_val]; ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [he1_only.2, inv_mul_cancel₀ he1_only.1]
    rw [heq]; exact (opKerQ h).smul_mem _ (hM_mem 2 (by decide) 2)
  by_cases he2_only : e1 = 0 ∧ e2 ≠ 0
  · refine hper2_21 ?_
    have heq : (fun p : Fin 3 × Fin 3 => if p = (2, 1) then (1 : ℂ) else 0) = e2⁻¹ • M 2 2 := by
      rw [hM22_val]; ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [he2_only.1, inv_mul_cancel₀ he2_only.2]
    rw [heq]; exact (opKerQ h).smul_mem _ (hM_mem 2 (by decide) 2)
  by_cases hf1_only : f1 ≠ 0 ∧ f2 = 0
  · refine hprod_e 1 ?_
    have heq : (fun p : Fin 3 × Fin 3 => if p = (1, 1) then (1 : ℂ) else 0) = f1⁻¹ • M 2 3 := by
      rw [hM23_val]; ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [hf1_only.2, inv_mul_cancel₀ hf1_only.1]
    rw [heq]; exact (opKerQ h).smul_mem _ (hM_mem 2 (by decide) 3)
  by_cases hf2_only : f1 = 0 ∧ f2 ≠ 0
  · refine hper2_21 ?_
    have heq : (fun p : Fin 3 × Fin 3 => if p = (2, 1) then (1 : ℂ) else 0) = f2⁻¹ • M 2 3 := by
      rw [hM23_val]; ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [hf2_only.1, inv_mul_cancel₀ hf2_only.2]
    rw [heq]; exact (opKerQ h).smul_mem _ (hM_mem 2 (by decide) 3)
  -- Now only 3 subcases left: `C2a (f1,f2 ≠ 0)`, `C2b (f1=f2=0, e1,e2 ≠ 0)`, `C2c (e1=e2=f1=f2=0)`!
  by_cases hf2 : f2 ≠ 0
  · -- Subcase C2a (`f1 ≠ 0, f2 ≠ 0`): `p = q = s = 0` ⇒ `Kv 0 = r2 • Kv 3`, contradicting `hK_li`!
    exfalso
    have hf1 : f1 ≠ 0 := fun h0 => hf2_only ⟨h0, hf2⟩
    have hcr := fun X hX r hr =>
      hcram (M 2 3) (M 1 2) X (hM_mem 2 (by decide) 3) (hM_mem 1 (by decide) 2) hX
        (1, 1) (2, 2) r (by decide) (by decide) hr
    have hm23_11 : M 2 3 (1, 1) = f1 := by rw [hM23_val]; simp
    have hm23_22 : M 2 3 (2, 2) = 0 := by rw [hM23_val]; simp
    have hm12_11 : M 1 2 (1, 1) = 0 := by
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, 
        hal.2.1, hga.2.1, hgauge.2.1, show R 1 1 1 = 0 from hd1]
    have hm12_22 : M 1 2 (2, 2) = f2 := by
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, 
        hal.2.2, hga.2.2, show R 2 1 1 = 0 from hd2, show R 2 2 2 = 0 from hg2, f2]
    have hX_zero : ∀ X ∈ opKerQ h, X (1, 1) = 0 → X (2, 2) = 0 →
        ∀ r : Fin 3 × Fin 3, r ≠ (0, 1) ∧ r ≠ (1, 2) → X r = 0 := fun X hX h11 h22 r hr => by
      have h1 := hcr X hX r hr
      rw [hm23_11, hm23_22, hm12_11, hm12_22, h11, h22] at h1
      exact (mul_eq_zero.mp (show f1 * f2 * X r = 0 by linear_combination h1)).resolve_left (mul_ne_zero hf1 hf2)
    -- `p = 0`, `s = 0`, and `q = 0` (from `M 1 0`, `M 1 3`, `f1 • M 1 1 - e1 • M 2 3`)!
    have hp : ∀ a : Fin 3, R a 0 0 = 0 := fun a => by
      have h1 := hX_zero (M 1 0) (hM_mem 1 (by decide) 0)
        (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 1).1, (hhess 1).2.1, hal.2.1, show R 1 1 1 = 0 from hd1])
        (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).1, (hhess 2).2.1, hal.2.2, show R 2 1 1 = 0 from hd2])
        (a, 0) (by fin_cases a <;> decide)
      simpa [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, hal.1, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2] using h1
    have hs : ∀ a : Fin 3, R a 0 3 = 0 := fun a => by
      have h1 := hX_zero (M 1 3) (hM_mem 1 (by decide) 3)
        (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, 
          hal.2.1, hgauge.2.2.2.2.1, show R 1 1 1 = 0 from hd1, show R 1 3 3 = 0 from ht1])
        (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, 
          hal.2.2, hgauge.2.2.1, show R 2 1 1 = 0 from hd2, show R 2 2 3 = 0 from hh2])
        (a, 0) (by fin_cases a <;> decide)
      simpa [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2,
        hal.1, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2, show R 0 2 3 = 0 from hh0, show R 0 3 3 = 0 from ht0] using h1
    have hq : ∀ a : Fin 3, R a 0 1 = 0 := fun a => by
      let X := f1 • M 1 1 - e1 • M 2 3
      have hXmem : X ∈ opKerQ h := (opKerQ h).sub_mem ((opKerQ h).smul_mem _ (hM_mem 1 (by decide) 1))
        ((opKerQ h).smul_mem _ (hM_mem 2 (by decide) 3))
      have h1 := hX_zero X hXmem
        (by simp [X, M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 1).1, (hhess 1).2.2,
          hal.2.1, hbe.2.1, hgauge.2.1, hgauge.2.2.2.2.1, show R 1 1 1 = 0 from hd1, show R 1 3 3 = 0 from ht1, e1, f1]; ring)
        (by simp [X, M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).1, (hhess 2).2.2,
          hal.2.2, hbe.2.2, hgauge.2.2.1, show R 2 1 1 = 0 from hd2, show R 2 2 2 = 0 from hg2, show R 2 2 3 = 0 from hh2])
        (a, 0) (by fin_cases a <;> decide)
      have hval : X (a, 0) = f1 * R a 0 1 := by
        simp [X, M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, 
          hal.1, hbe.1, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2, show R 0 2 2 = 0 from hg0, show R 0 2 3 = 0 from hh0]
      rw [hval] at h1; exact (mul_eq_zero.mp h1).resolve_left hf1
    -- Now `Kv 0 = [0, 0, 0, r0*w1, r1*w1, r2*w1, 0, 0, 0]`, so `Kv 0 (1, 1) = Kv 0 (2, 2) = 0` ⇒ `r0*w1 = r1*w1 = 0` ⇒ `Kv 0 = r2 • Kv 3`!
    have hK0_val : ∀ a b : Fin 3, Kv 0 (a, b) = if a = 1 then R b 0 2 * w 1 else 0 := fun a b => by
      fin_cases a <;> fin_cases b <;>
        simp [Kv, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_four,
          (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2, (hhess 1).1, (hhess 1).2.1, (hhess 1).2.2, (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
          hal.1, hal.2.1, hal.2.2, hbe.1, hbe.2.1, hbe.2.2, hga.1, hga.2.1, hga.2.2,
          hgauge.1, hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.1, hgauge.2.2.2.2.2,
          show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2, show R 0 2 3 = 0 from hh0, show R 2 2 3 = 0 from hh2,
          hp 0, hp 1, hp 2, hq 0, hq 1, hq 2, hs 0, hs 1, hs 2]
    have hr0w1 : R 0 0 2 * w 1 = 0 := by
      have hc2 := hcram (M 2 3) (M 1 2) (Kv 0) (hM_mem 2 (by decide) 3) (hM_mem 1 (by decide) 2) (hK_mem 0)
        (2, 1) (2, 2) (1, 0) (by decide) (by decide) (by decide)
      have hm23_21 : M 2 3 (2, 1) = f2 := by rw [hM23_val]; simp
      have hm12_21 : M 1 2 (2, 1) = f1 := by
        simp [M, Matrix.mul_apply, Fin.sum_univ_four, 
          hal.2.1, hga.2.2,
          show R 1 1 1 = 0 from hd1, show R 2 2 2 = 0 from hg2, f1]
      rw [hm23_21, hm23_22, hm12_21, hm12_22, hK0_val 2 1, hK0_val 2 2, hK0_val 1 0] at hc2
      simp only [Fin.reduceEq, ite_false, ite_true, mul_zero, zero_mul, sub_zero, add_zero] at hc2
      exact (mul_eq_zero.mp (show f2 ^ 2 * (R 0 0 2 * w 1) = 0 by linear_combination hc2)).resolve_left (pow_ne_zero 2 hf2)
    have hr1w1 : R 1 0 2 * w 1 = 0 := by
      have hc2 := hcram (M 2 3) (M 1 2) (Kv 0) (hM_mem 2 (by decide) 3) (hM_mem 1 (by decide) 2) (hK_mem 0)
        (2, 1) (2, 2) (1, 1) (by decide) (by decide) (by decide)
      have hm23_21 : M 2 3 (2, 1) = f2 := by rw [hM23_val]; simp
      have hm12_21 : M 1 2 (2, 1) = f1 := by
        simp [M, Matrix.mul_apply, Fin.sum_univ_four, 
          hal.2.1, hga.2.2,
          show R 1 1 1 = 0 from hd1, show R 2 2 2 = 0 from hg2, f1]
      rw [hm23_21, hm23_22, hm12_21, hm12_22, hK0_val 2 1, hK0_val 2 2, hK0_val 1 1] at hc2
      simp only [Fin.reduceEq, ite_false, ite_true, mul_zero, zero_mul, sub_zero, add_zero] at hc2
      exact (mul_eq_zero.mp (show f2 ^ 2 * (R 1 0 2 * w 1) = 0 by linear_combination hc2)).resolve_left (pow_ne_zero 2 hf2)
    have hK3 : ∀ a b : Fin 3, Kv 3 (a, b) = if (a, b) = (1, 2) then w 1 else 0 := fun a b => by
      fin_cases a <;> fin_cases b <;>
        simp [Kv, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_four,
          (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2, (hhess 1).1, (hhess 1).2.1, (hhess 1).2.2,
          (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
          hbe.1, hbe.2.1, hbe.2.2, hga.1, hga.2.1, hga.2.2, hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.2.1,
          show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2, show R 0 2 3 = 0 from hh0, show R 2 2 3 = 0 from hh2,
          show R 0 3 3 = 0 from ht0, show R 1 3 3 = 0 from ht1]
    have hdep : Kv 0 - r2 • Kv 3 = 0 := by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [hK0_val, hK3, hr0w1, hr1w1, r2]
    have h0 := Fintype.linearIndependent_iff.mp hK_li ![1, 0, 0, -r2] (by
      ext p; have hp' := congr_fun hdep p
      simp only [Fin.sum_univ_four, vec4_0, vec4_1, vec4_2, vec4_3, one_smul, zero_smul, add_zero, 
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp'
      linear_combination hp') 0
    exact one_ne_zero h0
  push Not at hf2
  have hf1 : f1 = 0 := by by_contra h1; exact hf1_only ⟨h1, hf2⟩
  -- Now `f1 = f2 = 0`! Split on `e2 ≠ 0` (`C2b`) vs `e2 = 0` (`C2c`)!
  by_cases he2 : e2 ≠ 0
  · -- Subcase C2b (`f1 = f2 = 0, e1 ≠ 0, e2 ≠ 0`): `p = r = s = 0` ⇒ `E00 ∈ K` OR `Kv 0 ∥ Kv 2`!
    have he1 : e1 ≠ 0 := fun h0 => he2_only ⟨h0, he2⟩
    have hm22_11 : M 2 2 (1, 1) = e1 := by rw [hM22_val]; simp
    have hm22_21 : M 2 2 (2, 1) = e2 := by rw [hM22_val]; simp
    have hm11_11 : M 1 1 (1, 1) = e1 := by
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 1).2.2,
        hal.2.1, hbe.2.1, show R 1 1 1 = 0 from hd1, e1]
    have hm11_21 : M 1 1 (2, 1) = 0 := by
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, 
        (hhess 2).2.2, hal.2.1, hbe.2.2, show R 1 1 1 = 0 from hd1, show R 2 1 1 = 0 from hd2]
    have hcr := fun X hX r hr =>
      hcram (M 1 1) (M 2 2) X (hM_mem 1 (by decide) 1) (hM_mem 2 (by decide) 2) hX
        (1, 1) (2, 1) r (by decide) (by decide) hr
    have hX_zero : ∀ X ∈ opKerQ h, X (1, 1) = 0 → X (2, 1) = 0 →
        ∀ r : Fin 3 × Fin 3, r ≠ (0, 1) ∧ r ≠ (1, 2) → X r = 0 := fun X hX h11 h21 r hr => by
      have h1 := hcr X hX r hr
      rw [hm11_11, hm11_21, hm22_11, hm22_21, h11, h21] at h1
      exact (mul_eq_zero.mp (show e1 * e2 * X r = 0 by linear_combination h1)).resolve_left (mul_ne_zero he1 he2)
    have hp : ∀ a : Fin 3, R a 0 0 = 0 := fun a => by
      have h1 := hX_zero (M 1 0) (hM_mem 1 (by decide) 0)
        (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 1).1, (hhess 1).2.1, hal.2.1, show R 1 1 1 = 0 from hd1])
        (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).1, (hhess 2).2.1,
          hal.2.1, hal.2.2, show R 1 1 1 = 0 from hd1])
        (a, 0) (by fin_cases a <;> decide)
      simpa [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, hal.1, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2] using h1
    have hr : ∀ a : Fin 3, R a 0 2 = 0 := fun a => by
      have h1 := hX_zero (M 1 2) (hM_mem 1 (by decide) 2)
        (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, 
          hal.2.1, hga.2.1, hgauge.2.1, show R 1 1 1 = 0 from hd1])
        (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, 
          hal.2.1, hga.2.2,
          show R 1 1 1 = 0 from hd1, show R 2 2 2 = 0 from hg2, show R 1 1 3 = 0 from hf1])
        (a, 0) (by fin_cases a <;> decide)
      simpa [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2,
        hal.1, hbe.1, hga.1, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2, show R 0 2 2 = 0 from hg0] using h1
    have hs : ∀ a : Fin 3, R a 0 3 = 0 := fun a => by
      have h1 := hX_zero (M 1 3) (hM_mem 1 (by decide) 3)
        (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, 
          hal.2.1, hgauge.2.2.2.2.1, show R 1 1 1 = 0 from hd1, show R 1 3 3 = 0 from ht1])
        (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, 
          hal.2.1, hgauge.2.2.1,
          show R 1 1 1 = 0 from hd1, show R 2 2 3 = 0 from hh2])
        (a, 0) (by fin_cases a <;> decide)
      simpa [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2,
        hal.1, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2, show R 0 2 3 = 0 from hh0, show R 0 3 3 = 0 from ht0] using h1
    -- Compute `Kv 0` and `Kv 2` explicitly!
    have hK0_val : ∀ a b : Fin 3, Kv 0 (a, b) = R b 0 1 * ((if a = 0 then w 0 else if a = 1 then e1 * w 2 else e2 * w 2)) := fun a b => by
      fin_cases a <;> fin_cases b <;>
        simp [Kv, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_four,
          (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2, (hhess 1).1, (hhess 1).2.1, (hhess 1).2.2, (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
          hal.1, hal.2.1, hal.2.2, hbe.1, hbe.2.1, hbe.2.2, hga.1, hga.2.1, hga.2.2,
          hgauge.1, hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.1, hgauge.2.2.2.2.2,
          show R 1 1 1 = 0 from hd1, show R 2 1 1 = 0 from hd2, show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2,
          show R 0 2 3 = 0 from hh0, show R 2 2 3 = 0 from hh2, show R 0 3 3 = 0 from ht0, show R 1 3 3 = 0 from ht1,
          show R 1 1 3 = 0 from hf1, show R 2 1 3 = 0 from hf2,
          hp 0, hp 1, hp 2, hr 0, hr 1, hr 2, hs 0, hs 1, hs 2, e1, e2] <;> ring
    have hK2_val : ∀ a b : Fin 3, Kv 2 (a, b) =
        (if (a, b) = (0, 1) then w 0 else if (a, b) = (1, 1) then e1 * w 2 else if (a, b) = (2, 1) then e2 * w 2 else 0) := fun a b => by
      fin_cases a <;> fin_cases b <;>
        simp [Kv, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_four,
          (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2, (hhess 1).1, (hhess 1).2.1, (hhess 1).2.2, (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
          hal.1, hal.2.1, hal.2.2, hbe.1, hbe.2.1, hbe.2.2, hga.1, hga.2.1, hga.2.2,
          hgauge.1, hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.1, hgauge.2.2.2.2.2,
          show R 1 1 1 = 0 from hd1, show R 2 1 1 = 0 from hd2, show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2,
          show R 0 2 3 = 0 from hh0, show R 2 2 3 = 0 from hh2, show R 0 3 3 = 0 from ht0, show R 1 3 3 = 0 from ht1,
          show R 1 1 3 = 0 from hf1, show R 2 1 3 = 0 from hf2, e1, e2]
    -- Cramer on `Kv 0` at `(0, 2)` and `(2, 2)` gives `q2 * w0 = 0` and `q2 * w2 = 0`!
    have hq2w0 : q2 * w 0 = 0 := by
      have h1 := hcr (Kv 0) (hK_mem 0) (0, 2) (by decide)
      have hm11_02 : M 1 1 (0, 2) = 0 := by
        simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.2, hal.2.2, hbe.1, hgauge.1, show R 2 1 1 = 0 from hd2]
      have hm22_02 : M 2 2 (0, 2) = 0 := by rw [hM22_val]; simp
      rw [hm11_11, hm11_21, hm22_11, hm22_21, hm11_02, hm22_02, hK0_val 0 2] at h1
      simp only [Fin.reduceEq, ite_true, ite_false] at h1
      exact (mul_eq_zero.mp (show e1 * e2 * (q2 * w 0) = 0 by dsimp [q2]; linear_combination h1)).resolve_left (mul_ne_zero he1 he2)
    have hq2w2 : q2 * w 2 = 0 := by
      have h1 := hcr (Kv 0) (hK_mem 0) (2, 2) (by decide)
      have hm11_22 : M 1 1 (2, 2) = 0 := by
        simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).2.2, hal.2.2, hbe.2.2, show R 2 1 1 = 0 from hd2]
      have hm22_22 : M 2 2 (2, 2) = 0 := by rw [hM22_val]; simp
      rw [hm11_11, hm11_21, hm22_11, hm22_21, hm11_22, hm22_22, hK0_val 2 2] at h1
      simp only [Fin.reduceEq, ite_false] at h1
      have hmul : e1 * e2 ^ 2 * (q2 * w 2) = 0 := by dsimp [q2]; linear_combination h1
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero he1 (pow_ne_zero 2 he2))
    by_cases hq2 : q2 ≠ 0
    · exfalso
      have hw0 : w 0 = 0 := (mul_eq_zero.mp hq2w0).resolve_left hq2
      have hw2 : w 2 = 0 := (mul_eq_zero.mp hq2w2).resolve_left hq2
      have hK0_0 : Kv 0 = 0 := by ext ⟨a, b⟩; rw [hK0_val]; fin_cases a <;> simp [hw0, hw2]
      exact one_ne_zero (Fintype.linearIndependent_iff.mp hK_li ![1, 0, 0, 0] (by ext p; simp [Fin.sum_univ_four, hK0_0]) 0)
    push Not at hq2
    -- With `q2 = 0`: `M 1 1 (2, 0) = q2 = 0` and `M 2 2 (2, 0) = 0`, so Cramer on `Kv 0` at `(2, 0)` gives `q0 * w2 = 0`!
    have hq0w2 : q0 * w 2 = 0 := by
      have h1 := hcr (Kv 0) (hK_mem 0) (2, 0) (by decide)
      have hm11_20 : M 1 1 (2, 0) = 0 := by
        simp [M, Matrix.mul_apply, Fin.sum_univ_four, 
          hal.1, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2, show R 2 0 1 = 0 from hq2]
      have hm22_20 : M 2 2 (2, 0) = 0 := by rw [hM22_val]; simp
      rw [hm11_11, hm11_21, hm22_11, hm22_21, hm11_20, hm22_20, hK0_val 2 0] at h1
      simp only [Fin.reduceEq, ite_false] at h1
      have hmul : e1 * e2 ^ 2 * (q0 * w 2) = 0 := by dsimp [q0]; linear_combination h1
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero he1 (pow_ne_zero 2 he2))
    by_cases hw2 : w 2 = 0
    · -- `w 2 = 0`: `Kv 0 - q1 • Kv 2 = (q0 * w 0) • E00 ∈ K` with `q0 * w 0 ≠ 0` (by `hK_li`) → product state!
      have hq0w0_ne : q0 * w 0 ≠ 0 := by
        intro h0
        have hdep : Kv 0 - q1 • Kv 2 = 0 := by
          ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
            simp [hK0_val, hK2_val, hw2, show R 2 0 1 = 0 from hq2, show R 0 0 1 = q0 from rfl, show R 1 0 1 = q1 from rfl, h0]
        exact one_ne_zero (Fintype.linearIndependent_iff.mp hK_li ![1, 0, -q1, 0] (by
          ext p; have hp' := congr_fun hdep p
          simp only [Fin.sum_univ_four, vec4_0, vec4_1, vec4_2, vec4_3, one_smul, zero_smul, add_zero, 
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp'
          linear_combination hp') 0)
      refine hprod_e 0 ?_
      have hq0_ne : q0 ≠ 0 := left_ne_zero_of_mul hq0w0_ne
      have hw0_ne : w 0 ≠ 0 := right_ne_zero_of_mul hq0w0_ne
      have heq : (fun p : Fin 3 × Fin 3 => if p = (0, 0) then (1 : ℂ) else 0) = (q0 * w 0)⁻¹ • (Kv 0 - q1 • Kv 2) := by
        ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
          simp [hK0_val, hK2_val, hw2, show R 2 0 1 = 0 from hq2, show R 0 0 1 = q0 from rfl, show R 1 0 1 = q1 from rfl]
        field_simp [hq0_ne, hw0_ne]
      rw [heq]; exact (opKerQ h).smul_mem _ ((opKerQ h).sub_mem (hK_mem 0) ((opKerQ h).smul_mem _ (hK_mem 2)))
    · -- `w 2 ≠ 0` ⇒ `q0 = 0` ⇒ `Kv 0 = q1 • Kv 2`, contradicting `hK_li`!
      exfalso
      have hq0 : q0 = 0 := (mul_eq_zero.mp hq0w2).resolve_right hw2
      have hdep : Kv 0 - q1 • Kv 2 = 0 := by
        ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
          simp [hK0_val, hK2_val, show R 0 0 1 = 0 from hq0, show R 2 0 1 = 0 from hq2, show R 1 0 1 = q1 from rfl]
      exact one_ne_zero (Fintype.linearIndependent_iff.mp hK_li ![1, 0, -q1, 0] (by
        ext p; have hp' := congr_fun hdep p
        simp only [Fin.sum_univ_four, vec4_0, vec4_1, vec4_2, vec4_3, one_smul, zero_smul, add_zero, 
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp'
        linear_combination hp') 0)
  push Not at he2
  have he1 : e1 = 0 := by by_contra h1; exact he1_only ⟨h1, he2⟩
  exact hessenberg_nf1_c2c_ff h hdimK hdim3 h6 R w hM_mem hK_mem hK_li hhess hal hbe hga hgauge
    hE01 hE12 hd1 hd2 he1 he2 hf1 hf2 hg0 hg2 hh0 hh2 ht0 ht1


/-! #### Part 4C (continued): Hessenberg NF2 (`α = e₀, β = e₁, γ = e₀ + e₁`, gauge `d₀ = g₁ = t₀ = e₀ = h₁ = f₀ = 0`) -/

/-- Helper for NF2: when `E₀₁, E₁₀ + E₁₁ ∈ K` (`dim K = 4`) and `dim(K ⊓ S ⊗ S) ≤ 2` (`S = span{e₀, e₁}`),
    every `Y ∈ K` vanishing on the 5 coordinates outside `S ⊗ S` (`(0,2), (1,2), (2,0), (2,1), (2,2)`)
    satisfies `Y (0, 0) = 0 ∧ Y (1, 0) = Y (1, 1)`! -/
private lemma nf2_in_S_eq (K : Submodule ℂ (TwoQudit 3))
    (S : Submodule ℂ (Qudit 3)) (hS : S = Submodule.span ℂ {Pi.single (0 : Fin 3) (1 : ℂ), Pi.single 1 1})
    (h01 : (fun p : Fin 3 × Fin 3 => if p = (0, 1) then (1 : ℂ) else 0) ∈ K)
    (h10_11 : (fun p : Fin 3 × Fin 3 => (if p = (1, 0) then (1 : ℂ) else 0) + (if p = (1, 1) then 1 else 0)) ∈ K)
    (hdim2 : Module.finrank ℂ ↥(K ⊓ tensorSubspace S S) ≤ 2)
    (Y : TwoQudit 3) (hYK : Y ∈ K)
    (hY02 : Y (0, 2) = 0) (hY12 : Y (1, 2) = 0) (hY20 : Y (2, 0) = 0) (hY21 : Y (2, 1) = 0) (hY22 : Y (2, 2) = 0) :
    Y (0, 0) = 0 ∧ Y (1, 0) = Y (1, 1) := by
  let E01 : TwoQudit 3 := fun p => if p = (0, 1) then 1 else 0
  let E10_11 : TwoQudit 3 := fun p => (if p = (1, 0) then 1 else 0) + (if p = (1, 1) then 1 else 0)
  have hmemS : ∀ v : Qudit 3, v 2 = 0 → v ∈ S := fun v hv2 => by
    rw [hS, Submodule.mem_span_pair]; refine ⟨v 0, v 1, ?_⟩; ext i; fin_cases i <;> simp [hv2]
  have hli2 : LinearIndependent ℂ ![E01, E10_11] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
    · simpa [Fin.sum_univ_two, E01, E10_11] using congr_fun hg (0, 1)
    · simpa [Fin.sum_univ_two, E01, E10_11] using congr_fun hg (1, 0)
  have hsp_le : Submodule.span ℂ {E01, E10_11} ≤ K ⊓ tensorSubspace S S := by
    rw [Submodule.span_le]; rintro _ (rfl | rfl)
    · exact ⟨h01, (mem_tensorSubspace_iff_slices S S _).mpr ⟨fun _ => hmemS _ (by simp [E01]), fun _ => hmemS _ (by simp [E01])⟩⟩
    · exact ⟨h10_11, (mem_tensorSubspace_iff_slices S S _).mpr ⟨fun _ => hmemS _ (by simp [E10_11]), fun _ => hmemS _ (by simp [E10_11])⟩⟩
  have hdim_sp : Module.finrank ℂ (Submodule.span ℂ ({E01, E10_11} : Set (TwoQudit 3))) = 2 := by
    have hset : Submodule.span ℂ ({E01, E10_11} : Set (TwoQudit 3)) = Submodule.span ℂ (Set.range ![E01, E10_11]) := by
      congr 1; exact range_vec2_ex _ _
    rw [hset, finrank_span_eq_card hli2]; simp
  have heq_sp : Submodule.span ℂ {E01, E10_11} = K ⊓ tensorSubspace S S :=
    Submodule.eq_of_le_of_finrank_eq hsp_le (by have := Submodule.finrank_mono hsp_le; omega)
  have hY_in : Y ∈ Submodule.span ℂ {E01, E10_11} := by
    rw [heq_sp]; refine ⟨hYK, (mem_tensorSubspace_iff_slices S S Y).mpr ⟨fun b => hmemS _ ?_, fun a => hmemS _ ?_⟩⟩
    · fin_cases b; exact hY20; exact hY21; exact hY22
    · fin_cases a; exact hY02; exact hY12; exact hY22
  rw [Submodule.mem_span_pair] at hY_in; rcases hY_in with ⟨a, b, rfl⟩
  simp [E01, E10_11]

/-- Helper for NF2: Cramer identity + inside-`S⊗S` relations for `Ma, Mb, X ∈ K` with coordinates `p, q, r` outside `S⊗S`! -/
private lemma nf2_cramer_all (K : Submodule ℂ (TwoQudit 3)) (hdimK : Module.finrank ℂ K = 4)
    (S : Submodule ℂ (Qudit 3)) (hS : S = Submodule.span ℂ {Pi.single (0 : Fin 3) (1 : ℂ), Pi.single 1 1})
    (h01 : (fun p : Fin 3 × Fin 3 => if p = (0, 1) then (1 : ℂ) else 0) ∈ K)
    (h10_11 : (fun p : Fin 3 × Fin 3 => (if p = (1, 0) then (1 : ℂ) else 0) + (if p = (1, 1) then 1 else 0)) ∈ K)
    (hdim2 : Module.finrank ℂ ↥(K ⊓ tensorSubspace S S) ≤ 2)
    (Ma Mb X : TwoQudit 3) (hMa : Ma ∈ K) (hMb : Mb ∈ K) (hX : X ∈ K)
    (p q : Fin 3 × Fin 3) (hp : p.1 = 2 ∨ p.2 = 2) (hq : q.1 = 2 ∨ q.2 = 2) :
    let det := Ma p * Mb q - Ma q * Mb p
    let cA := X p * Mb q - X q * Mb p
    let cB := Ma p * X q - Ma q * X p
    let Y : TwoQudit 3 := det • X - cA • Ma - cB • Mb
    (∀ r : Fin 3 × Fin 3, r.1 = 2 ∨ r.2 = 2 → Y r = 0) ∧ Y (0, 0) = 0 ∧ Y (1, 0) = Y (1, 1) := by
  intro det cA cB Y
  let E01 : TwoQudit 3 := fun x => if x = (0, 1) then 1 else 0
  let E10_11 : TwoQudit 3 := fun x => (if x = (1, 0) then 1 else 0) + (if x = (1, 1) then 1 else 0)
  have hli2 : LinearIndependent ℂ ![E01, E10_11] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
    · simpa [Fin.sum_univ_two, E01, E10_11] using congr_fun hg (0, 1)
    · simpa [Fin.sum_univ_two, E01, E10_11] using congr_fun hg (1, 0)
  have hout : ∀ r : Fin 3 × Fin 3, r.1 = 2 ∨ r.2 = 2 → Y r = 0 := fun r hr => by
    have hE01_z : ∀ x : Fin 3 × Fin 3, x.1 = 2 ∨ x.2 = 2 → E01 x = 0 := by
      rintro ⟨a, b⟩ (h | h) <;> dsimp only at h <;> subst h <;> simp [E01]
    have hE10_z : ∀ x : Fin 3 × Fin 3, x.1 = 2 ∨ x.2 = 2 → E10_11 x = 0 := by
      rintro ⟨a, b⟩ (h | h) <;> dsimp only at h <;> subst h <;> simp [E10_11]
    have hdet := det3_eq_zero_of_dim4_two_outside K hdimK E01 E10_11 h01 h10_11 hli2 p q r
      ⟨hE01_z p hp, hE01_z q hq, hE01_z r hr⟩ ⟨hE10_z p hp, hE10_z q hq, hE10_z r hr⟩
      Ma Mb X hMa hMb hX
    rw [Matrix.det_fin_three] at hdet
    simp only [Matrix.of_apply, vec3_0, vec3_1, vec3_2] at hdet
    dsimp [Y, det, cA, cB]; linear_combination hdet
  have hYK : Y ∈ K := K.sub_mem (K.sub_mem (K.smul_mem _ hX) (K.smul_mem _ hMa)) (K.smul_mem _ hMb)
  have hin := nf2_in_S_eq K S hS h01 h10_11 hdim2 Y hYK
    (hout (0, 2) (Or.inr rfl)) (hout (1, 2) (Or.inr rfl)) (hout (2, 0) (Or.inl rfl))
    (hout (2, 1) (Or.inl rfl)) (hout (2, 2) (Or.inl rfl))
  exact ⟨hout, hin.1, hin.2⟩

/-- **NF2 `D3` Closure (`K = span{E₀₁, E₁₀ + E₁₁, u ⊗ e₀, v ⊗ u}`, `u 2 ≠ 0`, `g₃ ≥ 4`)**! -/
private lemma nf2_d3_uv_ff (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 4)
    (hdim3 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3))
    (u v : Qudit 3) (hu2 : u 2 ≠ 0) (hv_ne : v ≠ 0)
    (hK_eq : opKerQ h = Submodule.span ℂ
      ({ (fun p : Fin 3 × Fin 3 => if p = (0, 1) then (1 : ℂ) else 0),
         (fun p : Fin 3 × Fin 3 => (if p = (1, 0) then (1 : ℂ) else 0) + (if p = (1, 1) then 1 else 0)),
         tensorVecQ u (Pi.single 0 1), tensorVecQ v u } : Set (TwoQudit 3))) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  classical
  let E01 : TwoQudit 3 := fun p => if p = (0, 1) then 1 else 0
  let E10_11 : TwoQudit 3 := fun p => (if p = (1, 0) then 1 else 0) + (if p = (1, 1) then 1 else 0)
  have hE01 : E01 ∈ opKerQ h := by rw [hK_eq]; exact Submodule.subset_span (Or.inl rfl)
  have hE10_11 : E10_11 ∈ opKerQ h := by rw [hK_eq]; exact Submodule.subset_span (Or.inr (Or.inl rfl))
  have hue0 : tensorVecQ u (Pi.single 0 1) ∈ opKerQ h := by rw [hK_eq]; exact Submodule.subset_span (Or.inr (Or.inr (Or.inl rfl)))
  have hvu : tensorVecQ v u ∈ opKerQ h := by rw [hK_eq]; exact Submodule.subset_span (Or.inr (Or.inr (Or.inr rfl)))
  -- Change basis `{e₀, e₁, (u 2)⁻¹ • u}`! Notice `E01` and `E10 + E11` are BOTH invariant!
  let u0 := (u 2)⁻¹ * u 0; let u1 := (u 2)⁻¹ * u 1
  let E : Matrix (Fin 3) (Fin 3) ℂ := ![![1, 0, u0], ![0, 1, u1], ![0, 0, 1]]
  have hE : IsUnit E.det := by rw [isUnit_iff_ne_zero, Matrix.det_fin_three]; simp [E]
  suffices hff1 : ∀ L : ℕ, IsFF1DOpenQ (localBasisOp3 h E) L by
    intro L; exact (isFF1DOpenQ_localBasisOp3_iff h E hE L).mp (hff1 L)
  let h1 := localBasisOp3 h E
  have hdimK1 : Module.finrank ℂ (opKerQ h1) = 4 := by rw [finrank_opKerQ_localBasisOp3 h E hE, hdimK]
  have hdim3_1 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h1 3) := by rw [finrank_gs_localBasisOp3 h E hE 3]; exact hdim3
  let a := v 0 - u0 * v 2; let b := v 1 - u1 * v 2; let c := v 2
  have habc_nz : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
    by_contra hall; push Not at hall; rcases hall with ⟨ha, hb, hc⟩
    apply hv_ne; ext i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · change v 0 = 0; linear_combination ha + u0 * hc
    · change v 1 = 0; linear_combination hb + u1 * hc
    · exact hc
  let E20 : TwoQudit 3 := fun p => if p = (2, 0) then 1 else 0
  let M3 : TwoQudit 3 := tensorVecQ ![a, b, c] (Pi.single 2 1)
  have hE01_1 : E01 ∈ opKerQ h1 := by
    rw [mem_opKerQ_localBasisOp3_iff]
    have heq : localBasisE2 E *ᵥ E01 = E01 := by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
        simp [localBasisE2, E, E01, Matrix.mulVec, dotProduct]
    rw [heq]; exact hE01
  have hE10_11_1 : E10_11 ∈ opKerQ h1 := by
    rw [mem_opKerQ_localBasisOp3_iff]
    have heq : localBasisE2 E *ᵥ E10_11 = E10_11 := by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
        simp [localBasisE2, E, E10_11, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
    rw [heq]; exact hE10_11
  have hE20_1 : E20 ∈ opKerQ h1 := by
    rw [mem_opKerQ_localBasisOp3_iff]
    have heq : localBasisE2 E *ᵥ E20 = (u 2)⁻¹ • tensorVecQ u (Pi.single 0 1) := by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
        simp [localBasisE2, E, E20, tensorVecQ, u0, u1, Matrix.mulVec, dotProduct, 
          inv_mul_cancel₀ hu2]
    rw [heq]; exact (opKerQ h).smul_mem _ hue0
  have hM3_1 : M3 ∈ opKerQ h1 := by
    rw [mem_opKerQ_localBasisOp3_iff]
    have heq : localBasisE2 E *ᵥ M3 = (u 2)⁻¹ • tensorVecQ v u := by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
        simp [localBasisE2, E, M3, tensorVecQ, a, b, c, u0, u1, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          Fin.sum_univ_three] <;> field_simp [hu2] <;> ring
    rw [heq]; exact (opKerQ h).smul_mem _ hvu
  -- Check the 4 periodic-state cases (`a=b=0`, `b=c=0`, `a=c=0`, `c=0 ∧ a=b`)!
  by_cases hc1 : a = 0 ∧ b = 0
  · have hc_ne : c ≠ 0 := (habc_nz.resolve_left (not_not.mpr hc1.1)).resolve_left (not_not.mpr hc1.2)
    have h22 : tensorVecQ (Pi.single 2 1) (Pi.single 2 1) ∈ opKerQ h1 := by
      have heq : tensorVecQ (Pi.single 2 1) (Pi.single 2 1) = c⁻¹ • M3 := by
        ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [tensorVecQ, M3, hc1.1, hc1.2, inv_mul_cancel₀ hc_ne]
      rw [heq]; exact (opKerQ h1).smul_mem _ hM3_1
    exact (prodStateQ_ff_all_geometries h1 ⟨Pi.single 2 1, fun h0 => by have := congr_fun h0 2; simp at this, h22⟩).1
  by_cases hc2 : b = 0 ∧ c = 0
  · have ha_ne : a ≠ 0 := habc_nz.resolve_right (not_or.mpr ⟨not_not.mpr hc2.1, not_not.mpr hc2.2⟩)
    have h02 : tensorVecQ (Pi.single 0 1) (Pi.single 2 1) ∈ opKerQ h1 := by
      have heq : tensorVecQ (Pi.single 0 1) (Pi.single 2 1) = a⁻¹ • M3 := by
        ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [tensorVecQ, M3, hc2.1, hc2.2, inv_mul_cancel₀ ha_ne]
      rw [heq]; exact (opKerQ h1).smul_mem _ hM3_1
    have h20' : tensorVecQ (Pi.single 2 1) (Pi.single 0 1) ∈ opKerQ h1 := by
      convert hE20_1 using 1; ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [tensorVecQ, E20]
    exact period2_prodState_imp_ff (fun h0 => by have := congr_fun h0 0; simp at this)
      (fun h0 => by have := congr_fun h0 2; simp at this) h02 h20'
  by_cases hc3 : a = 0 ∧ c = 0
  · have hb_ne : b ≠ 0 := (habc_nz.resolve_left (not_not.mpr hc3.1)).resolve_right (not_not.mpr hc3.2)
    have h12' : tensorVecQ (Pi.single 1 1) (Pi.single 2 1) ∈ opKerQ h1 := by
      have heq : tensorVecQ (Pi.single 1 1) (Pi.single 2 1) = b⁻¹ • M3 := by
        ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [tensorVecQ, M3, hc3.1, hc3.2, inv_mul_cancel₀ hb_ne]
      rw [heq]; exact (opKerQ h1).smul_mem _ hM3_1
    have h01' : tensorVecQ (Pi.single 0 1) (Pi.single 1 1) ∈ opKerQ h1 := by
      convert hE01_1 using 1; ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [tensorVecQ, E01]
    have h20' : tensorVecQ (Pi.single 2 1) (Pi.single 0 1) ∈ opKerQ h1 := by
      convert hE20_1 using 1; ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [tensorVecQ, E20]
    exact period3_prodState_imp_ff (fun h0 => by have := congr_fun h0 0; simp at this)
      (fun h0 => by have := congr_fun h0 1; simp at this) (fun h0 => by have := congr_fun h0 2; simp at this)
      h01' h12' h20'
  by_cases hc4 : c = 0 ∧ a = b
  · -- `e₀ → e₁ → (e₀ + e₁) → e₂ → e₀` (period-4)!
    have ha_ne : a ≠ 0 := fun ha => hc1 ⟨ha, hc4.2.symm.trans ha⟩
    let e01v : Qudit 3 := Pi.single 0 1 + Pi.single 1 1
    have he01_ne : e01v ≠ 0 := fun h0 => by have := congr_fun h0 0; simp [e01v] at this
    have h01' : tensorVecQ (Pi.single 0 1) (Pi.single 1 1) ∈ opKerQ h1 := by
      convert hE01_1 using 1; ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [tensorVecQ, E01]
    have h1_01 : tensorVecQ (Pi.single 1 1) e01v ∈ opKerQ h1 := by
      convert hE10_11_1 using 1; ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [tensorVecQ, e01v, E10_11]
    have h01_2 : tensorVecQ e01v (Pi.single 2 1) ∈ opKerQ h1 := by
      have heq : tensorVecQ e01v (Pi.single 2 1) = a⁻¹ • M3 := by
        ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
          simp [tensorVecQ, e01v, M3, hc4.1, ← hc4.2, inv_mul_cancel₀ ha_ne]
      rw [heq]; exact (opKerQ h1).smul_mem _ hM3_1
    have h20' : tensorVecQ (Pi.single 2 1) (Pi.single 0 1) ∈ opKerQ h1 := by
      convert hE20_1 using 1; ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [tensorVecQ, E20]
    exact period4_prodState_imp_ff (fun h0 => by have := congr_fun h0 0; simp at this)
      (fun h0 => by have := congr_fun h0 1; simp at this) he01_ne
      (fun h0 => by have := congr_fun h0 2; simp at this) h01' h1_01 h01_2 h20'
  -- Otherwise prove `dim G_3(h1) ≤ 3`!
  exfalso
  have hli4 : LinearIndependent ℂ ![E01, E20, E10_11, M3] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hg3 : g 3 = 0 := by
      rcases habc_nz with ha | hb | hc
      · exact (mul_eq_zero.mp (by simpa [Fin.sum_univ_four, E01, E20, E10_11, M3, tensorVecQ] using congr_fun hg (0, 2))).resolve_right ha
      · exact (mul_eq_zero.mp (by simpa [Fin.sum_univ_four, E01, E20, E10_11, M3, tensorVecQ] using congr_fun hg (1, 2))).resolve_right hb
      · exact (mul_eq_zero.mp (by simpa [Fin.sum_univ_four, E01, E20, E10_11, M3, tensorVecQ] using congr_fun hg (2, 2))).resolve_right hc
    intro i; fin_cases i
    · simpa [Fin.sum_univ_four, hg3, E01, E20, E10_11, M3] using congr_fun hg (0, 1)
    · simpa [Fin.sum_univ_four, hg3, E01, E20, E10_11, M3] using congr_fun hg (2, 0)
    · simpa [Fin.sum_univ_four, hg3, E01, E20, E10_11, M3] using congr_fun hg (1, 0)
    · exact hg3
  have hK1_eq : opKerQ h1 = Submodule.span ℂ {E01, E20, E10_11, M3} := by
    have hle : Submodule.span ℂ {E01, E20, E10_11, M3} ≤ opKerQ h1 := by
      rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl | rfl)
      · exact hE01_1
      · exact hE20_1
      · exact hE10_11_1
      · exact hM3_1
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    have hset : Submodule.span ℂ {E01, E20, E10_11, M3} = Submodule.span ℂ (Set.range ![E01, E20, E10_11, M3]) := by
      congr 1; exact range_vec4_ex _ _ _ _
    rw [hset, finrank_span_eq_card hli4, hdimK1]; simp
  let muF : TwoQudit 3 →ₗ[ℂ] ℂ :=
    if a = 0 then
      if b = 0 then { toFun := fun X => c⁻¹ * X (2, 2), map_add' := fun _ _ => by simp [mul_add], map_smul' := fun _ _ => by simp; ring }
      else { toFun := fun X => b⁻¹ * X (1, 2), map_add' := fun _ _ => by simp [mul_add], map_smul' := fun _ _ => by simp; ring }
    else { toFun := fun X => a⁻¹ * X (0, 2), map_add' := fun _ _ => by simp [mul_add], map_smul' := fun _ _ => by simp; ring }
  have hX_rules : ∀ X ∈ opKerQ h1,
      X (0, 0) = 0 ∧ X (2, 1) = 0 ∧ X (1, 0) = X (1, 1) ∧
      X (0, 2) = a * muF X ∧ X (1, 2) = b * muF X ∧ X (2, 2) = c * muF X := by
    intro X hX; rw [hK1_eq] at hX
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
    · rintro _ (rfl | rfl | rfl | rfl)
      · by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [E01, muF, ha, hb]
      · by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [E20, muF, ha, hb]
      · by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [E10_11, muF, ha, hb]
      · have hmu : muF M3 = 1 := by
          by_cases ha : a = 0
          · by_cases hb : b = 0
            · have hc' : c ≠ 0 := (habc_nz.resolve_left (not_not.mpr ha)).resolve_left (not_not.mpr hb)
              simp [muF, ha, hb, M3, tensorVecQ, inv_mul_cancel₀ hc']
            · simp [muF, ha, hb, M3, tensorVecQ]
          · simp [muF, ha, M3, tensorVecQ]
        simp [hmu, M3, tensorVecQ]
    · simp
    · rintro _ _ _ _ ⟨a1,a2,a3,a4,a5,a6⟩ ⟨b1,b2,b3,b4,b5,b6⟩
      refine ⟨by simp [a1,b1], by simp [a2,b2], by simp [a3,b3], ?_, ?_, ?_⟩ <;> simp only [Pi.add_apply, map_add]
      · linear_combination a4 + b4
      · linear_combination a5 + b5
      · linear_combination a6 + b6
    · rintro α _ _ ⟨a1,a2,a3,a4,a5,a6⟩
      refine ⟨by simp [a1], by simp [a2], by simp [a3], ?_, ?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul, map_smul]
      · linear_combination α * a4
      · linear_combination α * a5
      · linear_combination α * a6
  -- Project `G_3(h1)` onto `(Φ(0,1,0), muF(sL 0), Φ(2,0,1))` and prove INJECTIVE!
  let sL (Φ : GroundSpace1DOpenQ h1 3) (k : Fin 3) : TwoQudit 3 := fun p => Φ.val ![p.1, p.2, k]
  let sR (Φ : GroundSpace1DOpenQ h1 3) (i : Fin 3) : TwoQudit 3 := fun p => Φ.val ![i, p.1, p.2]
  have hsL_add : ∀ Φ₁ Φ₂, sL (Φ₁ + Φ₂) 0 = sL Φ₁ 0 + sL Φ₂ 0 := fun _ _ => rfl
  have hsL_smul : ∀ (α : ℂ) Φ, sL (α • Φ) 0 = α • sL Φ 0 := fun _ _ => rfl
  let π3 : GroundSpace1DOpenQ h1 3 →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun Φ => ![Φ.val ![0, 1, 0], muF (sL Φ 0), Φ.val ![2, 0, 1]],
      map_add' := fun Φ₁ Φ₂ => by
        ext i; fin_cases i
        · rfl
        · exact (congr_arg muF (hsL_add Φ₁ Φ₂)).trans (map_add muF _ _)
        · rfl
      map_smul' := fun α Φ => by
        ext i; fin_cases i
        · simp
        · exact (congr_arg muF (hsL_smul α Φ)).trans (map_smul muF _ _)
        · simp }
  have hπ3_inj : Function.Injective π3 := by
    rw [injective_iff_map_eq_zero]; intro Φ h0
    have z010 : Φ.val ![0, 1, 0] = 0 := congr_fun h0 0
    have hmu0 : muF (sL Φ 0) = 0 := congr_fun h0 1
    have z201 : Φ.val ![2, 0, 1] = 0 := congr_fun h0 2
    have hL : ∀ k : Fin 3,
        Φ.val ![0, 0, k] = 0 ∧ Φ.val ![2, 1, k] = 0 ∧ Φ.val ![1, 0, k] = Φ.val ![1, 1, k] ∧
        Φ.val ![0, 2, k] = a * muF (sL Φ k) ∧ Φ.val ![1, 2, k] = b * muF (sL Φ k) ∧ Φ.val ![2, 2, k] = c * muF (sL Φ k) := fun k =>
      hX_rules (sL Φ k) (sliceSpanL3_le_opKerQ h1 (Submodule.subset_span ⟨Φ.val, Φ.2, k, rfl⟩))
    have hR : ∀ i : Fin 3,
        Φ.val ![i, 0, 0] = 0 ∧ Φ.val ![i, 2, 1] = 0 ∧ Φ.val ![i, 1, 0] = Φ.val ![i, 1, 1] ∧
        Φ.val ![i, 0, 2] = a * muF (sR Φ i) ∧ Φ.val ![i, 1, 2] = b * muF (sR Φ i) ∧ Φ.val ![i, 2, 2] = c * muF (sR Φ i) := fun i =>
      hX_rules (sR Φ i) (sliceSpanR3_le_opKerQ h1 (Submodule.subset_span ⟨Φ.val, Φ.2, i, rfl⟩))
    have hmu1 : muF (sL Φ 1) = 0 := by
      rcases habc_nz with ha | hb | hc
      · exact (mul_eq_zero.mp ((hL 1).2.2.2.1.symm.trans (hR 0).2.1)).resolve_left ha
      · exact (mul_eq_zero.mp ((hL 1).2.2.2.2.1.symm.trans (hR 1).2.1)).resolve_left hb
      · exact (mul_eq_zero.mp ((hL 1).2.2.2.2.2.symm.trans (hR 2).2.1)).resolve_left hc
    have hMu0a : a * muF (sR Φ 0) = 0 := (hR 0).2.2.2.1.symm.trans (hL 2).1
    have hMu2b : b * muF (sR Φ 2) = 0 := (hR 2).2.2.2.2.1.symm.trans (hL 2).2.1
    have hMu1ab : (a - b) * muF (sR Φ 1) = 0 := by
      have e1 : Φ.val ![1, 0, 2] = a * muF (sR Φ 1) := (hR 1).2.2.2.1
      have e2 : Φ.val ![1, 1, 2] = b * muF (sR Φ 1) := (hR 1).2.2.2.2.1
      have e3 : Φ.val ![1, 0, 2] = Φ.val ![1, 1, 2] := (hL 2).2.2.1
      linear_combination -e1 + e2 + e3
    have hmu2_Mu : a * muF (sL Φ 2) = c * muF (sR Φ 0) ∧ b * muF (sL Φ 2) = c * muF (sR Φ 1) ∧ c * muF (sL Φ 2) = c * muF (sR Φ 2) :=
      ⟨(hL 2).2.2.2.1.symm.trans (hR 0).2.2.2.2.2, (hL 2).2.2.2.2.1.symm.trans (hR 1).2.2.2.2.2, (hL 2).2.2.2.2.2.symm.trans (hR 2).2.2.2.2.2⟩
    have hMu_all : muF (sL Φ 2) = 0 ∧ muF (sR Φ 0) = 0 ∧ muF (sR Φ 1) = 0 ∧ muF (sR Φ 2) = 0 := by
      by_cases hc : c ≠ 0
      · have hMu2_eq : muF (sR Φ 2) = muF (sL Φ 2) := mul_left_cancel₀ hc hmu2_Mu.2.2.symm
        have hmu2 : muF (sL Φ 2) = 0 := by
          by_cases ha : a ≠ 0
          · have hMu0 : muF (sR Φ 0) = 0 := (mul_eq_zero.mp hMu0a).resolve_left ha
            exact (mul_eq_zero.mp (by rw [hMu0, mul_zero] at hmu2_Mu; exact hmu2_Mu.1)).resolve_left ha
          · push Not at ha; have hb : b ≠ 0 := fun hb => hc1 ⟨ha, hb⟩
            have hMu2 : muF (sR Φ 2) = 0 := (mul_eq_zero.mp hMu2b).resolve_left hb
            rwa [hMu2_eq] at hMu2
        exact ⟨hmu2, (mul_eq_zero.mp (by simp only [hmu2, mul_zero] at hmu2_Mu; exact hmu2_Mu.1.symm)).resolve_left hc,
          (mul_eq_zero.mp (by simp only [hmu2, mul_zero] at hmu2_Mu; exact hmu2_Mu.2.1.symm)).resolve_left hc, hMu2_eq.trans hmu2⟩
      · push Not at hc
        have ha : a ≠ 0 := fun ha => hc3 ⟨ha, hc⟩
        have hb : b ≠ 0 := fun hb => hc2 ⟨hb, hc⟩
        have hab : a - b ≠ 0 := fun hsub => hc4 ⟨hc, sub_eq_zero.mp hsub⟩
        exact ⟨(mul_eq_zero.mp (by rw [hc, zero_mul] at hmu2_Mu; exact hmu2_Mu.1)).resolve_left ha,
          (mul_eq_zero.mp hMu0a).resolve_left ha, (mul_eq_zero.mp hMu1ab).resolve_left hab, (mul_eq_zero.mp hMu2b).resolve_left hb⟩
    obtain ⟨hmu2, hMu0, hMu1, hMu2⟩ := hMu_all
    apply Subtype.ext; ext s
    have hs : ![s 0, s 1, s 2] = s := by funext k; fin_cases k <;> rfl
    rw [← hs]; change Φ.val ![s 0, s 1, s 2] = 0
    rcases (show s 0 = 0 ∨ s 0 = 1 ∨ s 0 = 2 by omega) with h0 | h0 | h0 <;>
    rcases (show s 1 = 0 ∨ s 1 = 1 ∨ s 1 = 2 by omega) with h1 | h1 | h1 <;>
    rcases (show s 2 = 0 ∨ s 2 = 1 ∨ s 2 = 2 by omega) with h2 | h2 | h2 <;>
    rw [h0, h1, h2] <;>
      first
      | exact z010 | exact z201
      | exact (hL 0).1 | exact (hL 1).1 | exact (hL 2).1 | exact (hL 0).2.1 | exact (hL 1).2.1 | exact (hL 2).2.1
      | exact (hR 1).1 | exact (hR 2).1 | exact (hR 0).2.1 | exact (hR 1).2.1 | exact (hR 2).2.1
      | (rw [← (hR 0).2.2.1, z010])
      | (rw [(hR 0).2.2.2.2.1, hMu0, mul_zero])
      | (rw [(hR 1).2.2.2.1, hMu1, mul_zero])
      | (rw [(hR 1).2.2.2.2.1, hMu1, mul_zero])
      | (rw [(hR 2).2.2.2.1, hMu2, mul_zero])
      | (rw [(hL 0).2.2.2.1, hmu0, mul_zero])
      | (rw [(hL 2).2.2.2.1, hmu2, mul_zero])
      | (rw [(hL 0).2.2.2.2.1, hmu0, mul_zero])
      | (rw [(hL 2).2.2.2.2.1, hmu2, mul_zero])
      | (rw [(hL 0).2.2.2.2.2, hmu0, mul_zero])
      | (rw [(hL 2).2.2.2.2.2, hmu2, mul_zero])
      | (rw [← (hL 0).2.2.1, (hR 1).1])
      | (rw [← (hR 1).2.2.1, ← (hL 0).2.2.1, (hR 1).1])
      | (rw [(hL 1).2.2.1, ← (hR 1).2.2.1, ← (hL 0).2.2.1, (hR 1).1])
  have hle := LinearMap.finrank_le_finrank_of_injective hπ3_inj; simp at hle; omega

/-- Helper (extracted from `hessenberg_nf2_ff`): `t2 ≠ 0` contradiction. -/
private lemma hessenberg_nf2_t2_ne_false (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 4)
    (R : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ)
    (hM_mem : ∀ (i : Fin 4), i ≠ 0 → ∀ (j : Fin 4), (fun p : Fin 3 × Fin 3 => (R p.2 * R p.1) i j) ∈ opKerQ h)
    (him_rk : ∀ c : Fin 4 → ℂ, (∀ a : Fin 3, ∀ j : Fin 4, ∑ i : Fin 4, c i * R a i j = 0) → c = 0)
    (hhess : ∀ a : Fin 3, R a 2 0 = 0 ∧ R a 3 0 = 0 ∧ R a 3 1 = 0)
    (hal : R 0 1 0 = 1 ∧ R 1 1 0 = 0 ∧ R 2 1 0 = 0)
    (hbe : R 0 2 1 = 0 ∧ R 1 2 1 = 1 ∧ R 2 2 1 = 0)
    (hga : R 0 3 2 = 1 ∧ R 1 3 2 = 1 ∧ R 2 3 2 = 0)
    (hgauge : R 0 1 1 = 0 ∧ R 1 2 2 = 0 ∧ R 0 3 3 = 0 ∧ R 0 1 2 = 0 ∧ R 1 2 3 = 0 ∧ R 0 1 3 = 0)
    (S : Submodule ℂ (Qudit 3)) (hS : S = Submodule.span ℂ {Pi.single (0 : Fin 3) (1 : ℂ), Pi.single 1 1})
    (hdim2 : Module.finrank ℂ ↥(opKerQ h ⊓ tensorSubspace S S) ≤ 2)
    (hE01 : (fun p : Fin 3 × Fin 3 => if p = (0, 1) then (1 : ℂ) else 0) ∈ opKerQ h)
    (hE10_11 : (fun p : Fin 3 × Fin 3 => (if p = (1, 0) then (1 : ℂ) else 0) + (if p = (1, 1) then 1 else 0)) ∈ opKerQ h)
    (ht2 : R 2 3 3 ≠ 0) : False := by
  let M : Fin 4 → Fin 4 → TwoQudit 3 := fun i j p => (R p.2 * R p.1) i j
  let d1 := R 1 1 1; let d2 := R 2 1 1
  let e1 := R 1 1 2; let e2 := R 2 1 2
  let f1 := R 1 1 3; let f2 := R 2 1 3
  let g0 := R 0 2 2; let g2 := R 2 2 2
  let h0 := R 0 2 3; let h2 := R 2 2 3
  let t1 := R 1 3 3; let t2 := R 2 3 3
  have hcram := fun Ma Mb X hMa hMb hX p q hp hq =>
    nf2_cramer_all (opKerQ h) hdimK S hS hE01 hE10_11 hdim2 Ma Mb X hMa hMb hX p q hp hq
  have hcr := fun (i j : Fin 4) (hi : i ≠ 0) =>
    hcram (M 3 2) (M 3 3) (M i j) (hM_mem 3 (by decide) 2) (hM_mem 3 (by decide) 3) (hM_mem i hi j)
      (0, 2) (2, 2) (Or.inr rfl) (Or.inl rfl)
  -- `M 3 2 (0,2) = t2, M 3 2 (2,2) = 0, M 3 3 (0,2) = 0, M 3 3 (2,2) = t2^2` (`det = t2^3`)!
  have hm32_02 : M 3 2 (0, 2) = t2 := by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).2.1, (hhess 2).2.2, hga.1, hga.2.2, t2]
  have hm32_22 : M 3 2 (2, 2) = 0 := by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).2.1, (hhess 2).2.2, hga.2.2]
  have hm33_02 : M 3 3 (0, 2) = 0 := by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).2.1, (hhess 2).2.2, hga.2.2, hgauge.2.2.1]
  have hm33_22 : M 3 3 (2, 2) = t2 ^ 2 := by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).2.1, (hhess 2).2.2, hga.2.2, t2, pow_two]
  have h21 := hcr 2 1 (by decide)
  have hg2 : g2 = 0 := by
    have h1 := h21.1 (1, 2) (Or.inr rfl)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.2,
      (hhess 1).2.2, (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
      hbe.1, hbe.2.1, hbe.2.2, hga.1, hga.2.1, hga.2.2, hgauge.1, hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.2.1] at h1
    exact (mul_eq_zero.mp (show t2 ^ 3 * g2 = 0 by dsimp [t2, g2]; linear_combination h1)).resolve_left (pow_ne_zero 3 ht2)
  have hd2 : d2 = 0 := by
    have h1 := h21.1 (2, 1) (Or.inl rfl)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.2,
      (hhess 1).1, (hhess 1).2.1, (hhess 1).2.2, (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
      hbe.1, hbe.2.1, hbe.2.2, hga.1, hga.2.1, hga.2.2, hgauge.1, hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.2.1] at h1
    exact (mul_eq_zero.mp (show t2 ^ 3 * d2 = 0 by dsimp [t2, d2]; linear_combination h1)).resolve_left (pow_ne_zero 3 ht2)
  have hd1 : d1 = g0 := by
    have h1 := h21.2.2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2,
      (hhess 1).1, (hhess 1).2.1, (hhess 1).2.2, (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
      hbe.1, hbe.2.1, hbe.2.2, hga.1, hga.2.1, hga.2.2, hgauge.1, hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.2.1] at h1
    have hmul : t2 ^ 3 * (g0 - d1) = 0 := by dsimp [t2, g0, d1]; linear_combination h1
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 ht2))).symm
  have h22 := hcr 2 2 (by decide)
  have he2 : e2 = 0 := by
    have h1 := h22.1 (2, 1) (Or.inl rfl)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      M, Matrix.mul_apply, Fin.sum_univ_four, 
      (hhess 1).1, (hhess 1).2.1, (hhess 1).2.2, (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
      hbe.2.1, hbe.2.2, hga.1, hga.2.1, hga.2.2, hgauge.2.1, hgauge.2.2.1,
      hgauge.2.2.2.1, hgauge.2.2.2.2.1, show R 2 2 2 = 0 from hg2] at h1
    exact (mul_eq_zero.mp (show t2 ^ 3 * e2 = 0 by dsimp [t2, e2]; linear_combination h1)).resolve_left (pow_ne_zero 3 ht2)
  have hh2_eq : g0 * (g0 * t2 - h2) + h0 * t2 = 0 := by
    have h1 := h22.2.1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2,
      (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
      hbe.1, hbe.2.2, hga.1, hga.2.2, hgauge.2.2.1,
      hgauge.2.2.2.1, show R 2 2 2 = 0 from hg2] at h1
    have hmul : t2 ^ 2 * (g0 * (g0 * t2 - h2) + h0 * t2) = 0 := by dsimp [t2, g0, h2, h0]; linear_combination h1
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 ht2)
  have he1_eq : h0 * t2 + h2 * t1 - e1 * t2 = 0 := by
    have h1 := h22.2.2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2,
      (hhess 1).1, (hhess 1).2.1, (hhess 1).2.2, (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
      hbe.1, hbe.2.1, hbe.2.2, hga.1, hga.2.1, hga.2.2, hgauge.2.1, hgauge.2.2.1,
      hgauge.2.2.2.1, hgauge.2.2.2.2.1, show R 2 2 2 = 0 from hg2] at h1
    have hmul : t2 ^ 2 * (h0 * t2 + h2 * t1 - e1 * t2) = 0 := by dsimp [t2, h0, h2, t1, e1]; linear_combination h1
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 ht2)
  have h23 := hcr 2 3 (by decide)
  have h23_20 : g0 * h2 * t2 + h0 * t2 ^ 2 - h2 ^ 2 = 0 := by
    have h1 := h23.1 (2, 0) (Or.inl rfl)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2,
      (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
      hbe.1, hbe.2.2, hga.1, hga.2.2, hgauge.2.2.1,
      hgauge.2.2.2.1, hgauge.2.2.2.2.2, show R 2 2 2 = 0 from hg2] at h1
    have hmul : t2 ^ 2 * (g0 * h2 * t2 + h0 * t2 ^ 2 - h2 ^ 2) = 0 := by dsimp [t2, g0, h2, h0]; linear_combination h1
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 ht2)
  have h23_0 : h0 * (g0 * t2 - h2) = 0 := by
    have h1 := h23.2.1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2,
      (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
      hbe.1, hbe.2.2, hga.1, hga.2.2, hgauge.2.2.1,
      hgauge.2.2.2.1, hgauge.2.2.2.2.2, show R 2 2 2 = 0 from hg2] at h1
    have hmul : t2 ^ 2 * (h0 * (g0 * t2 - h2)) = 0 := by dsimp [t2, h0, g0, h2]; linear_combination h1
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 ht2)
  -- From `h23_0`, `hh2_eq`, `h23_20`: `h0 = 0` AND `h2 = g0 * t2`!
  have hh0 : h0 = 0 := by
    by_cases hgt : g0 * t2 - h2 = 0
    · rw [hgt, mul_zero, zero_add] at hh2_eq; exact (mul_eq_zero.mp hh2_eq).resolve_right ht2
    · exact (mul_eq_zero.mp h23_0).resolve_right hgt
  have hh2 : h2 = g0 * t2 := by
    rw [hh0, zero_mul, add_zero] at hh2_eq h23_20
    by_cases hg0' : g0 = 0
    · simp only [hg0', zero_mul, zero_sub] at h23_20; rw [hg0', zero_mul]; exact mul_self_eq_zero.mp (by linear_combination -h23_20)
    · exact (sub_eq_zero.mp ((mul_eq_zero.mp hh2_eq).resolve_left hg0')).symm
  have he1 : e1 = g0 * t1 := by rw [hh0, hh2] at he1_eq; exact (mul_eq_zero.mp (show t2 * (g0 * t1 - e1) = 0 by linear_combination he1_eq)).resolve_left ht2 |> sub_eq_zero.mp |> Eq.symm
  have hf1 : f1 = g0 * t1 ^ 2 := by
    have h1 := h23.2.2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2,
      (hhess 1).1, (hhess 1).2.1, (hhess 1).2.2, (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
      hbe.1, hbe.2.1, hbe.2.2, hga.1, hga.2.1, hga.2.2, hgauge.2.1, hgauge.2.2.1,
      hgauge.2.2.2.1, hgauge.2.2.2.2.1, hgauge.2.2.2.2.2, show R 2 2 2 = 0 from hg2,
      show R 0 2 3 = 0 from hh0, show R 2 2 3 = g0 * t2 from hh2] at h1
    have hmul : t2 ^ 3 * (g0 * t1 ^ 2 - f1) = 0 := by dsimp [t2, g0, t1, f1]; linear_combination h1
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 ht2))).symm
  have hf2 : f2 = g0 * t2 * (g0 + t1) := by
    have h1 := h23.1 (2, 1) (Or.inl rfl)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      M, Matrix.mul_apply, Fin.sum_univ_four, 
      (hhess 1).1, (hhess 1).2.1, (hhess 1).2.2, (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
      hbe.2.1, hbe.2.2, hga.1, hga.2.1, hga.2.2, hgauge.2.1, hgauge.2.2.1,
      hgauge.2.2.2.1, hgauge.2.2.2.2.1, hgauge.2.2.2.2.2, show R 2 2 2 = 0 from hg2,
      show R 0 2 3 = 0 from hh0, show R 2 2 3 = g0 * t2 from hh2] at h1
    have hmul : t2 ^ 3 * (f2 - g0 * t2 * (g0 + t1)) = 0 := by dsimp [t2, f2, g0, t1]; linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 ht2))
  -- Now extract ALL 12 entries of `row 0` from `M(1,0), M(1,1), M(1,2), M(1,3)` and show `row 0 = g0*(g0+t1) * row 2`!
  have h10 := hcr 1 0 (by decide); have h11 := hcr 1 1 (by decide)
  have h12 := hcr 1 2 (by decide); have h13 := hcr 1 3 (by decide)
  have hrow0 : ∀ (a : Fin 3) (j : Fin 4), R a 0 j = g0 * (g0 + t1) * R a 2 j := fun a j => by
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    · have hcr_j := hcr 1 0 (by decide)
      have h1 := hcr_j.2.1; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2, (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
        hal.1, hal.2.2, hga.1, hga.2.2, hgauge.1, hgauge.2.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2, show R 2 1 1 = 0 from hd2] at h1
      have hp0 : R 0 0 0 = 0 := (mul_eq_zero.mp (show t2 ^ 3 * R 0 0 0 = 0 by dsimp [t2]; linear_combination h1)).resolve_left (pow_ne_zero 3 ht2)
      simp [hp0, (hhess 0).1]
    · have hcr_j := hcr 1 1 (by decide)
      have h1 := hcr_j.2.1; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, (hhess 2).2.1, (hhess 2).2.2,
        hal.1, hal.2.2, hbe.1, hbe.2.2, hga.1, hga.2.2, hgauge.1, hgauge.2.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2, show R 2 1 1 = 0 from hd2] at h1
      have hq0 : R 0 0 1 = 0 := (mul_eq_zero.mp (show t2 ^ 3 * R 0 0 1 = 0 by dsimp [t2]; linear_combination h1)).resolve_left (pow_ne_zero 3 ht2)
      simp [hq0, hbe.1]
    · have hcr_j := hcr 1 2 (by decide)
      have h1 := hcr_j.2.1; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, (hhess 2).2.1, (hhess 2).2.2,
        hal.1, hal.2.2, hga.1, hga.2.2, hgauge.1, hgauge.2.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2,
        show R 2 1 1 = 0 from hd2, show R 2 1 2 = 0 from he2, show R 2 2 2 = 0 from hg2, show R 2 1 3 = g0 * t2 * (g0 + t1) from hf2] at h1
      have hmul : t2 ^ 3 * (R 0 0 2 - g0 * (g0 + t1) * g0) = 0 := by dsimp [t2, g0, t1]; linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 ht2))
    · have hcr_j := hcr 1 3 (by decide)
      have h1 := hcr_j.2.1; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, (hhess 2).2.1, (hhess 2).2.2,
        hal.1, hal.2.2, hga.1, hga.2.2, hgauge.1, hgauge.2.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2,
        show R 2 1 1 = 0 from hd2, show R 2 1 2 = 0 from he2, show R 0 2 3 = 0 from hh0] at h1
      have hs0 : R 0 0 3 = 0 := (mul_eq_zero.mp (show t2 ^ 3 * R 0 0 3 = 0 by dsimp [t2]; linear_combination h1)).resolve_left (pow_ne_zero 3 ht2)
      simp [hs0, show R 0 2 3 = 0 from hh0]
    · have hcr_j := hcr 1 0 (by decide)
      have h1 := hcr_j.2.2; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2, (hhess 1).1, (hhess 1).2.1, (hhess 1).2.2,
        (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2, hal.1, hal.2.1, hal.2.2, hga.1, hga.2.1, hga.2.2, hgauge.1, hgauge.2.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2,
        show R 2 1 1 = 0 from hd2] at h1
      have hp1 : R 1 0 0 = 0 := (mul_eq_zero.mp (show t2 ^ 3 * R 1 0 0 = 0 by dsimp [t2]; linear_combination h1)).resolve_left (pow_ne_zero 3 ht2)
      simp [hp1, (hhess 1).1]
    · have hcr_j := hcr 1 1 (by decide)
      have h1 := hcr_j.2.2; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, (hhess 1).2.1, (hhess 1).2.2,
        (hhess 2).2.1, (hhess 2).2.2, hal.1, hal.2.1, hal.2.2, hbe.1, hbe.2.1, hbe.2.2, hga.1, hga.2.1, hga.2.2, hgauge.1, hgauge.2.2.1,
        hgauge.2.2.2.1, hgauge.2.2.2.2.2, show R 2 1 1 = 0 from hd2, show R 1 1 1 = g0 from hd1, show R 1 1 2 = g0 * t1 from he1] at h1
      have hmul : t2 ^ 3 * (R 1 0 1 - g0 * (g0 + t1) * 1) = 0 := by dsimp [t2, g0, t1]; linear_combination h1
      simpa [hbe.2.1] using sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 ht2))
    · have hcr_j := hcr 1 2 (by decide)
      have h1 := hcr_j.2.2; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, (hhess 1).2.1, (hhess 1).2.2,
        (hhess 2).2.1, (hhess 2).2.2, hal.1, hal.2.1, hal.2.2, hga.1, hga.2.1, hga.2.2,
        hgauge.1, hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2, show R 2 1 1 = 0 from hd2,
        show R 1 1 1 = g0 from hd1, show R 1 1 2 = g0 * t1 from he1, show R 2 1 2 = 0 from he2,
        show R 2 2 2 = 0 from hg2, show R 1 1 3 = g0 * t1 ^ 2 from hf1, show R 2 1 3 = g0 * t2 * (g0 + t1) from hf2] at h1
      have hr1 : R 1 0 2 = 0 := (mul_eq_zero.mp (show t2 ^ 3 * R 1 0 2 = 0 by dsimp [t2, g0, t1]; linear_combination h1)).resolve_left (pow_ne_zero 3 ht2)
      simp [hr1, hgauge.2.1]
    · have hcr_j := hcr 1 3 (by decide)
      have h1 := hcr_j.2.2; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, (hhess 1).2.1, (hhess 1).2.2,
        (hhess 2).2.1, (hhess 2).2.2, hal.1, hal.2.1, hal.2.2, hga.1, hga.2.1, hga.2.2,
        hgauge.1, hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.1, hgauge.2.2.2.2.2, show R 2 1 1 = 0 from hd2,
        show R 1 1 1 = g0 from hd1, show R 2 1 2 = 0 from he2, show R 0 2 3 = 0 from hh0, show R 2 2 3 = g0 * t2 from hh2,
        show R 1 1 3 = g0 * t1 ^ 2 from hf1, show R 2 1 3 = g0 * t2 * (g0 + t1) from hf2] at h1
      have hs1 : R 1 0 3 = 0 := (mul_eq_zero.mp (show t2 ^ 3 * R 1 0 3 = 0 by dsimp [t2, g0, t1]; linear_combination h1)).resolve_left (pow_ne_zero 3 ht2)
      simp [hs1, hgauge.2.2.2.2.1]
    · have hcr_j := hcr 1 0 (by decide)
      have h1 := hcr_j.1 (2, 0) (Or.inl rfl); simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2, (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
        hal.1, hal.2.2, hga.1, hga.2.2, hgauge.1, hgauge.2.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2, show R 2 1 1 = 0 from hd2] at h1
      have hp2 : R 2 0 0 = 0 := (mul_eq_zero.mp (show t2 ^ 3 * R 2 0 0 = 0 by dsimp [t2]; linear_combination h1)).resolve_left (pow_ne_zero 3 ht2)
      simp [hp2, (hhess 2).1]
    · have hcr_j := hcr 1 1 (by decide)
      have h1 := hcr_j.1 (2, 0) (Or.inl rfl); simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, (hhess 2).2.1, (hhess 2).2.2,
        hal.1, hal.2.2, hbe.1, hbe.2.2, hga.1, hga.2.2, hgauge.1, hgauge.2.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2, show R 2 1 1 = 0 from hd2] at h1
      have hq2 : R 2 0 1 = 0 := (mul_eq_zero.mp (show t2 ^ 3 * R 2 0 1 = 0 by dsimp [t2]; linear_combination h1)).resolve_left (pow_ne_zero 3 ht2)
      simp [hq2, hbe.2.2]
    · have hcr_j := hcr 1 2 (by decide)
      have h1 := hcr_j.1 (2, 0) (Or.inl rfl); simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, (hhess 2).2.1, (hhess 2).2.2,
        hal.1, hal.2.2, hga.1, hga.2.2, hgauge.1, hgauge.2.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2,
        show R 2 1 1 = 0 from hd2, show R 2 1 2 = 0 from he2, show R 2 2 2 = 0 from hg2] at h1
      have hr2 : R 2 0 2 = 0 := (mul_eq_zero.mp (show t2 ^ 3 * R 2 0 2 = 0 by dsimp [t2]; linear_combination h1)).resolve_left (pow_ne_zero 3 ht2)
      simp [hr2, show R 2 2 2 = 0 from hg2]
    · have hcr_j := hcr 1 3 (by decide)
      have h1 := hcr_j.1 (2, 0) (Or.inl rfl); simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, (hhess 2).2.1, (hhess 2).2.2,
        hal.1, hal.2.2, hga.1, hga.2.2, hgauge.1, hgauge.2.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2,
        show R 2 1 1 = 0 from hd2, show R 2 1 2 = 0 from he2, show R 2 2 2 = 0 from hg2,
        show R 2 2 3 = g0 * t2 from hh2, show R 2 1 3 = g0 * t2 * (g0 + t1) from hf2] at h1
      have hmul : t2 ^ 3 * (R 2 0 3 - g0 * (g0 + t1) * (g0 * t2)) = 0 := by dsimp [t2, g0, t1]; linear_combination h1
      simpa [show R 2 2 3 = g0 * t2 from hh2] using sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 ht2))
  have hc0 := him_rk ![1, 0, -(g0 * (g0 + t1)), 0] fun a j => by
    simp only [Fin.sum_univ_four, vec4_0, vec4_1, vec4_2, vec4_3, one_mul, zero_mul, add_zero, hrow0 a j]; ring
  exact one_ne_zero (congr_fun hc0 0)

/-- Helper (extracted from `hessenberg_nf2_ff`): `t2 = 0, h2 ≠ 0` contradiction. -/
private lemma hessenberg_nf2_h2_ne_false (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 4)
    (R : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ)
    (hM_mem : ∀ (i : Fin 4), i ≠ 0 → ∀ (j : Fin 4), (fun p : Fin 3 × Fin 3 => (R p.2 * R p.1) i j) ∈ opKerQ h)
    (him_rk : ∀ c : Fin 4 → ℂ, (∀ a : Fin 3, ∀ j : Fin 4, ∑ i : Fin 4, c i * R a i j = 0) → c = 0)
    (hhess : ∀ a : Fin 3, R a 2 0 = 0 ∧ R a 3 0 = 0 ∧ R a 3 1 = 0)
    (hal : R 0 1 0 = 1 ∧ R 1 1 0 = 0 ∧ R 2 1 0 = 0)
    (hbe : R 0 2 1 = 0 ∧ R 1 2 1 = 1 ∧ R 2 2 1 = 0)
    (hga : R 0 3 2 = 1 ∧ R 1 3 2 = 1 ∧ R 2 3 2 = 0)
    (hgauge : R 0 1 1 = 0 ∧ R 1 2 2 = 0 ∧ R 0 3 3 = 0 ∧ R 0 1 2 = 0 ∧ R 1 2 3 = 0 ∧ R 0 1 3 = 0)
    (S : Submodule ℂ (Qudit 3)) (hS : S = Submodule.span ℂ {Pi.single (0 : Fin 3) (1 : ℂ), Pi.single 1 1})
    (hdim2 : Module.finrank ℂ ↥(opKerQ h ⊓ tensorSubspace S S) ≤ 2)
    (hE01 : (fun p : Fin 3 × Fin 3 => if p = (0, 1) then (1 : ℂ) else 0) ∈ opKerQ h)
    (hE10_11 : (fun p : Fin 3 × Fin 3 => (if p = (1, 0) then (1 : ℂ) else 0) + (if p = (1, 1) then 1 else 0)) ∈ opKerQ h)
    (ht2 : R 2 3 3 = 0) (hg2 : R 2 2 2 = 0) (hd2 : R 2 1 1 = 0) (hg0 : R 0 2 2 = 0) (ht1 : R 1 3 3 = 0) (hd1 : R 1 1 1 = 0)
    (hh2 : R 2 2 3 ≠ 0) : False := by
  let M : Fin 4 → Fin 4 → TwoQudit 3 := fun i j p => (R p.2 * R p.1) i j
  let e1 := R 1 1 2; let e2 := R 2 1 2
  let f1 := R 1 1 3; let f2 := R 2 1 3
  let h0 := R 0 2 3; let h2 := R 2 2 3
  have hcram := fun Ma Mb X hMa hMb hX p q hp hq =>
    nf2_cramer_all (opKerQ h) hdimK S hS hE01 hE10_11 hdim2 Ma Mb X hMa hMb hX p q hp hq
  have hcr := fun (i j : Fin 4) (hi : i ≠ 0) =>
    hcram (M 2 2) (M 3 3) (M i j) (hM_mem 2 (by decide) 2) (hM_mem 3 (by decide) 3) (hM_mem i hi j)
      (0, 2) (2, 0) (Or.inr rfl) (Or.inl rfl)
  have h22_02 : M 2 2 (0, 2) = h2 := by
    simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).1, hbe.2.2, hga.1, show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2, h2]
  have h22_20 : M 2 2 (2, 0) = 0 := by
    simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, hbe.1, hga.2.2, show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2]
  have h33_02 : M 3 3 (0, 2) = 0 := by
    simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).2.1, (hhess 2).2.2, hga.2.2, hgauge.2.2.1, show R 2 3 3 = 0 from ht2]
  have h33_20 : M 3 3 (2, 0) = h2 := by
    simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, hga.1, show R 2 3 3 = 0 from ht2, h2]
  have he2 : e2 = 0 := by
    have h1 := (hcr 1 3 (by decide)).1 (2, 2) (Or.inl rfl)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2,
      (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2, hal.2.2, hbe.2.2, hga.1, hga.2.2, hgauge.2.2.1,
      show R 2 1 1 = 0 from hd2, show R 2 2 2 = 0 from hg2, show R 2 3 3 = 0 from ht2] at h1
    exact (mul_eq_zero.mp (show h2 ^ 3 * e2 = 0 by dsimp [h2, e2]; linear_combination h1)).resolve_left (pow_ne_zero 3 hh2)
  have hf2 : f2 = 0 := by
    have h1 := (hcr 2 3 (by decide)).1 (2, 1) (Or.inl rfl)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2,
      (hhess 1).1, (hhess 1).2.1, (hhess 1).2.2, (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
      hbe.1, hbe.2.1, hbe.2.2, hga.1, hga.2.1, hga.2.2, hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.2.1, hgauge.2.2.2.2.2,
      show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2, show R 1 3 3 = 0 from ht1, show R 2 3 3 = 0 from ht2] at h1
    exact (mul_eq_zero.mp (show h2 ^ 2 * f2 = 0 by dsimp [h2, f2]; linear_combination h1)).resolve_left (pow_ne_zero 2 hh2)
  have hf1 : f1 = 0 := by
    have h1 := (hcr 2 3 (by decide)).2.2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2,
      (hhess 1).1, (hhess 1).2.1, (hhess 1).2.2, (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
      hbe.1, hbe.2.1, hbe.2.2, hga.1, hga.2.1, hga.2.2, hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.2.1, hgauge.2.2.2.2.2,
      show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2, show R 1 3 3 = 0 from ht1, show R 2 3 3 = 0 from ht2] at h1
    exact (mul_eq_zero.mp (show h2 ^ 2 * f1 = 0 by dsimp [h2, f1]; linear_combination -h1)).resolve_left (pow_ne_zero 2 hh2)
  have hrow0 : ∀ (a : Fin 3) (j : Fin 4), R a 0 j = e1 * R a 2 j := fun a j => by
    have h20_val : ∀ j' : Fin 4, R 2 0 j' = e1 * R 2 2 j' := fun j' => by
      have h1 := (hcr 1 j' (by decide)).1 (2, 1) (Or.inl rfl)
      rcases (show j' = 0 ∨ j' = 1 ∨ j' = 2 ∨ j' = 3 by omega) with rfl | rfl | rfl | rfl <;>
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2,
          (hhess 1).1, (hhess 1).2.1, (hhess 1).2.2, (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
          hal.1, hal.2.1, hal.2.2, hbe.1, hbe.2.1, hbe.2.2, hga.1, hga.2.1, hga.2.2,
          hgauge.1, hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.1, hgauge.2.2.2.2.2,
          show R 1 1 1 = 0 from hd1, show R 2 1 1 = 0 from hd2, show R 2 1 2 = 0 from he2,
          show R 1 1 3 = 0 from hf1, show R 2 1 3 = 0 from hf2, show R 0 2 2 = 0 from hg0,
          show R 2 2 2 = 0 from hg2, show R 1 3 3 = 0 from ht1, show R 2 3 3 = 0 from ht2] at h1 ⊢
      · have : R 2 0 0 = 0 := (mul_eq_zero.mp (show h2 ^ 2 * R 2 0 0 = 0 by dsimp [h2]; linear_combination -h1)).resolve_left (pow_ne_zero 2 hh2)
        simp [this]
      · have : R 2 0 1 = 0 := (mul_eq_zero.mp (show h2 ^ 2 * R 2 0 1 = 0 by dsimp [h2]; linear_combination -h1)).resolve_left (pow_ne_zero 2 hh2)
        simp [this]
      · have : R 2 0 2 = 0 := (mul_eq_zero.mp (show h2 ^ 2 * R 2 0 2 = 0 by dsimp [h2]; linear_combination -h1)).resolve_left (pow_ne_zero 2 hh2)
        simp [this]
      · have hmul : h2 ^ 2 * (R 2 0 3 - e1 * h2) = 0 := by dsimp [h2, e1]; linear_combination -h1
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hh2))
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
    · have h1 := (hcr 1 j (by decide)).2.1; have h20 := h20_val j
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2,
          (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2, hal.1, hal.2.2, hbe.1, hbe.2.2, hga.1, hga.2.2,
          hgauge.1, hgauge.2.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2,
          show R 2 1 1 = 0 from hd2, show R 2 1 2 = 0 from he2, show R 2 1 3 = 0 from hf2,
          show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2, show R 2 3 3 = 0 from ht2] at h1 h20 ⊢
      · have : R 0 0 0 = 0 := (mul_eq_zero.mp (show h2 ^ 2 * R 0 0 0 = 0 by dsimp [h2]; linear_combination h1 + h2 * h0 * h20)).resolve_left (pow_ne_zero 2 hh2)
        simp [this]
      · have : R 0 0 1 = 0 := (mul_eq_zero.mp (show h2 ^ 2 * R 0 0 1 = 0 by dsimp [h2]; linear_combination h1 + h2 * h0 * h20)).resolve_left (pow_ne_zero 2 hh2)
        simp [this]
      · have : R 0 0 2 = 0 := (mul_eq_zero.mp (show h2 ^ 2 * R 0 0 2 = 0 by dsimp [h2]; linear_combination h1 + h2 * h0 * h20)).resolve_left (pow_ne_zero 2 hh2)
        simp [this]
      · have hmul : h2 ^ 2 * (R 0 0 3 - e1 * h0) = 0 := by dsimp [h2, e1, h0] at h20 ⊢; linear_combination h1 + h2 * h0 * h20
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hh2))
    · have h1 := (hcr 1 j (by decide)).2.2
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2,
          (hhess 1).1, (hhess 1).2.1, (hhess 1).2.2, (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
          hal.1, hal.2.1, hal.2.2, hbe.1, hbe.2.1, hbe.2.2, hga.1, hga.2.1, hga.2.2,
          hgauge.1, hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.1, hgauge.2.2.2.2.2,
          show R 1 1 1 = 0 from hd1, show R 2 1 1 = 0 from hd2, show R 2 1 2 = 0 from he2,
          show R 1 1 3 = 0 from hf1, show R 2 1 3 = 0 from hf2, show R 0 2 2 = 0 from hg0,
          show R 2 2 2 = 0 from hg2, show R 1 3 3 = 0 from ht1, show R 2 3 3 = 0 from ht2] at h1 ⊢
      · have : R 1 0 0 = 0 := (mul_eq_zero.mp (show h2 ^ 2 * R 1 0 0 = 0 by dsimp [h2]; linear_combination h1)).resolve_left (pow_ne_zero 2 hh2)
        simp [this]
      · have hmul : h2 ^ 2 * (R 1 0 1 - e1) = 0 := by dsimp [h2, e1]; linear_combination h1
        simpa [hbe.2.1] using sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hh2))
      · have : R 1 0 2 = 0 := (mul_eq_zero.mp (show h2 ^ 2 * R 1 0 2 = 0 by dsimp [h2]; linear_combination h1)).resolve_left (pow_ne_zero 2 hh2)
        simp [this]
      · have : R 1 0 3 = 0 := (mul_eq_zero.mp (show h2 ^ 2 * R 1 0 3 = 0 by dsimp [h2]; linear_combination h1)).resolve_left (pow_ne_zero 2 hh2)
        simp [this]
    · exact h20_val j
  have hc0 := him_rk ![1, 0, -e1, 0] fun a j => by
    simp only [Fin.sum_univ_four, vec4_0, vec4_1, vec4_2, vec4_3, one_mul, zero_mul, add_zero, hrow0 a j]; ring
  exact one_ne_zero (congr_fun hc0 0)

/-- Helper (extracted from `hessenberg_nf2_ff`): Subcase D3 (`d = e = f = g = h = t = 0`). -/
private lemma hessenberg_nf2_d3_ff (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 4)
    (hdim3 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3))
    (R : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) (w : Fin 4 → ℂ)
    (hM_mem : ∀ (i : Fin 4), i ≠ 0 → ∀ (j : Fin 4), (fun p : Fin 3 × Fin 3 => (R p.2 * R p.1) i j) ∈ opKerQ h)
    (hK_mem : ∀ i : Fin 4, (fun p : Fin 3 × Fin 3 => ((R p.2 * R p.1) *ᵥ w) i) ∈ opKerQ h)
    (hK_li : LinearIndependent ℂ (fun i : Fin 4 => (fun p : Fin 3 × Fin 3 => ((R p.2 * R p.1) *ᵥ w) i)))
    (hhess : ∀ a : Fin 3, R a 2 0 = 0 ∧ R a 3 0 = 0 ∧ R a 3 1 = 0)
    (hal : R 0 1 0 = 1 ∧ R 1 1 0 = 0 ∧ R 2 1 0 = 0)
    (hbe : R 0 2 1 = 0 ∧ R 1 2 1 = 1 ∧ R 2 2 1 = 0)
    (hga : R 0 3 2 = 1 ∧ R 1 3 2 = 1 ∧ R 2 3 2 = 0)
    (hgauge : R 0 1 1 = 0 ∧ R 1 2 2 = 0 ∧ R 0 3 3 = 0 ∧ R 0 1 2 = 0 ∧ R 1 2 3 = 0 ∧ R 0 1 3 = 0)
    (hinS : ∀ Y : TwoQudit 3, Y ∈ opKerQ h →
      Y (0, 2) = 0 → Y (1, 2) = 0 → Y (2, 0) = 0 → Y (2, 1) = 0 → Y (2, 2) = 0 →
      Y (0, 0) = 0 ∧ Y (1, 0) = Y (1, 1))
    (hd1 : R 1 1 1 = 0) (hd2 : R 2 1 1 = 0) (he1 : R 1 1 2 = 0) (he2 : R 2 1 2 = 0)
    (hf1 : R 1 1 3 = 0) (hf2 : R 2 1 3 = 0) (hg0 : R 0 2 2 = 0) (hg2 : R 2 2 2 = 0)
    (hh0 : R 0 2 3 = 0) (hh2 : R 2 2 3 = 0) (ht1 : R 1 3 3 = 0) (ht2 : R 2 3 3 = 0) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  let M (i j : Fin 4) : TwoQudit 3 := fun p => (R p.2 * R p.1) i j
  let Kv (i : Fin 4) : TwoQudit 3 := fun p => ((R p.2 * R p.1) *ᵥ w) i
  change LinearIndependent ℂ Kv at hK_li
  let E01 : TwoQudit 3 := fun p => if p = (0, 1) then 1 else 0
  let E10_11 : TwoQudit 3 := fun p => (if p = (1, 0) then 1 else 0) + (if p = (1, 1) then 1 else 0)
  let colR (j : Fin 4) : Qudit 3 := fun a => R a 0 j
  have hcolR_mem : ∀ j : Fin 4, tensorVecQ (colR j) (Pi.single 0 1) ∈ opKerQ h := fun j => by
    have heq : tensorVecQ (colR j) (Pi.single 0 1) = M 1 j := by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
        simp [tensorVecQ, colR, M, Matrix.mul_apply, Fin.sum_univ_four,
          hal.1, hal.2.1, hal.2.2, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2,
          show R 1 1 1 = 0 from hd1, show R 2 1 1 = 0 from hd2, show R 1 1 2 = 0 from he1, show R 2 1 2 = 0 from he2,
          show R 1 1 3 = 0 from hf1, show R 2 1 3 = 0 from hf2]
    rw [heq]; exact hM_mem 1 (by decide) j
  let Ucol0 : Submodule ℂ (Qudit 3) := Submodule.span ℂ (Set.range colR)
  have hUcol_mem : ∀ x ∈ Ucol0, tensorVecQ x (Pi.single 0 1) ∈ opKerQ h := by
    intro x hx; refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩; exact hcolR_mem j
    · have : tensorVecQ (0 : Qudit 3) (Pi.single 0 1) = 0 := by ext p; simp [tensorVecQ]
      rw [this]; exact (opKerQ h).zero_mem
    · intro x₁ x₂ _ _ h1 h2
      have : tensorVecQ (x₁ + x₂) (Pi.single 0 1) = tensorVecQ x₁ (Pi.single 0 1) + tensorVecQ x₂ (Pi.single 0 1) := by ext p; simp [tensorVecQ, add_mul]
      rw [this]; exact (opKerQ h).add_mem h1 h2
    · intro α x₁ _ h1
      have : tensorVecQ (α • x₁) (Pi.single 0 1) = α • tensorVecQ x₁ (Pi.single 0 1) := by ext p; simp [tensorVecQ]; ring
      rw [this]; exact (opKerQ h).smul_mem α h1
  have hUcol_x2 : ∀ x ∈ Ucol0, x 2 = 0 → x = 0 := fun x hx hx2 => by
    have hin := hinS (tensorVecQ x (Pi.single 0 1)) (hUcol_mem x hx)
      (by simp [tensorVecQ]) (by simp [tensorVecQ]) (by simp [tensorVecQ, hx2])
      (by simp [tensorVecQ]) (by simp [tensorVecQ])
    simp only [tensorVecQ, Pi.single_eq_same, mul_one, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0), mul_zero] at hin
    ext i; fin_cases i; exact hin.1; exact hin.2; exact hx2
  let u : Qudit 3 := fun a => ∑ j : Fin 4, R a 0 j * w j
  have hu_in : u ∈ Ucol0 := by
    have heq : u = ∑ j : Fin 4, w j • colR j := by ext a; simp [u, colR, Finset.sum_apply, mul_comm]
    rw [heq]; exact Submodule.sum_mem _ fun j _ => Ucol0.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
  have hK1_eq : Kv 1 = tensorVecQ u (Pi.single 0 1) := by
    ext ⟨a, b⟩; fin_cases b <;>
      simp [Kv, u, tensorVecQ, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_four,
        hal.1, hal.2.1, hal.2.2, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2,
        show R 1 1 1 = 0 from hd1, show R 2 1 1 = 0 from hd2, show R 1 1 2 = 0 from he1, show R 2 1 2 = 0 from he2,
        show R 1 1 3 = 0 from hf1, show R 2 1 3 = 0 from hf2]
  have hu_ne : u ≠ 0 := fun h0 => one_ne_zero (Fintype.linearIndependent_iff.mp hK_li ![0, 1, 0, 0] (by
    ext p; simp [Fin.sum_univ_four, hK1_eq, h0, tensorVecQ]) 1)
  have hu2 : u 2 ≠ 0 := fun h0 => hu_ne (hUcol_x2 u hu_in h0)
  have hU_eq : Ucol0 = Submodule.span ℂ {u} := by
    ext x; constructor
    · intro hx; rw [Submodule.mem_span_singleton]; refine ⟨x 2 * (u 2)⁻¹, ?_⟩
      have hdiff := hUcol_x2 (x - (x 2 * (u 2)⁻¹) • u) (Ucol0.sub_mem hx (Ucol0.smul_mem _ hu_in)) (by simp [mul_assoc, inv_mul_cancel₀ hu2])
      exact (sub_eq_zero.mp hdiff).symm
    · intro hx; rw [Submodule.mem_span_singleton] at hx; rcases hx with ⟨α, rfl⟩; exact Ucol0.smul_mem _ hu_in
  have hK2_eq : Kv 2 = w 0 • E01 := by
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
      simp [Kv, E01, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_four,
        (hhess 0).1, (hhess 1).1, (hhess 2).1, hal.1, hal.2.1, hal.2.2, hbe.1, hbe.2.1, hbe.2.2,
        hgauge.1, hgauge.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.1, hgauge.2.2.2.2.2,
        show R 1 1 1 = 0 from hd1, show R 2 1 1 = 0 from hd2, show R 1 1 2 = 0 from he1, show R 2 1 2 = 0 from he2,
        show R 1 1 3 = 0 from hf1, show R 2 1 3 = 0 from hf2, show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2,
        show R 0 2 3 = 0 from hh0, show R 2 2 3 = 0 from hh2]
  have hK3_eq : Kv 3 = w 1 • E10_11 := by
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
      simp [Kv, E10_11, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_four,
        (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2, (hhess 1).1, (hhess 1).2.1, (hhess 1).2.2,
        (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
        hbe.1, hbe.2.1, hbe.2.2, hga.1, hga.2.1, hga.2.2, hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.2.1,
        show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2, show R 0 2 3 = 0 from hh0, show R 2 2 3 = 0 from hh2,
        show R 1 3 3 = 0 from ht1, show R 2 3 3 = 0 from ht2]
  have hw0_ne : w 0 ≠ 0 := fun h0 => one_ne_zero (Fintype.linearIndependent_iff.mp hK_li ![0, 0, 1, 0] (by ext p; simp [Fin.sum_univ_four, hK2_eq, h0]) 2)
  have hw1_ne : w 1 ≠ 0 := fun h0 => one_ne_zero (Fintype.linearIndependent_iff.mp hK_li ![0, 0, 0, 1] (by ext p; simp [Fin.sum_univ_four, hK3_eq, h0]) 3)
  have hcol_sc : ∀ j : Fin 4, ∃ lam : ℂ, colR j = lam • u := fun j => by
    have hm : colR j ∈ Submodule.span ℂ {u} := hU_eq ▸ Submodule.subset_span ⟨j, rfl⟩
    rw [Submodule.mem_span_singleton] at hm; rcases hm with ⟨lam, hlam⟩; exact ⟨lam, hlam.symm⟩
  choose lam hlam using hcol_sc
  let v : Qudit 3 := lam 0 • u + (w 0 * lam 1 + w 2 * lam 3) • Pi.single 0 1 + (w 1 * lam 2 + w 2 * lam 3) • Pi.single 1 1
  have hK0_vu : Kv 0 = tensorVecQ v u := by
    ext ⟨a, b⟩
    have hlam_eq : ∀ j : Fin 4, R b 0 j = lam j * u b := fun j => congr_fun (hlam j) b
    have hRa0 : (R a *ᵥ w) 0 = u a := rfl
    have hRa1 : (R a *ᵥ w) 1 = if a = 0 then w 0 else 0 := by
      fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hal.1, hal.2.1, hal.2.2,
        hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2, show R 1 1 1 = 0 from hd1, show R 2 1 1 = 0 from hd2,
        show R 1 1 2 = 0 from he1, show R 2 1 2 = 0 from he2, show R 1 1 3 = 0 from hf1, show R 2 1 3 = 0 from hf2]
    have hRa2 : (R a *ᵥ w) 2 = if a = 1 then w 1 else 0 := by
      fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, (hhess 0).1, (hhess 1).1, (hhess 2).1,
        hbe.1, hbe.2.1, hbe.2.2, hgauge.2.1, hgauge.2.2.2.2.1, show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2,
        show R 0 2 3 = 0 from hh0, show R 2 2 3 = 0 from hh2]
    have hRa3 : (R a *ᵥ w) 3 = if a = 0 ∨ a = 1 then w 2 else 0 := by
      fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        (hhess 0).2.1, (hhess 0).2.2, (hhess 1).2.1, (hhess 1).2.2, (hhess 2).2.1, (hhess 2).2.2,
        hga.1, hga.2.1, hga.2.2, hgauge.2.2.1, show R 1 3 3 = 0 from ht1, show R 2 3 3 = 0 from ht2]
    have hstep : Kv 0 (a, b) = (R b *ᵥ (R a *ᵥ w)) 0 := by
      rw [show Kv 0 (a, b) = ((R b * R a) *ᵥ w) 0 from rfl, ← Matrix.mulVec_mulVec]
    rw [hstep]
    change ∑ k : Fin 4, R b 0 k * (R a *ᵥ w) k = tensorVecQ v u (a, b)
    rw [Fin.sum_univ_four, hRa0, hRa1, hRa2, hRa3]
    simp only [hlam_eq 0, hlam_eq 1, hlam_eq 2, hlam_eq 3, v, tensorVecQ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    fin_cases a <;> simp <;> ring
  have hv_ne : v ≠ 0 := fun h0 => one_ne_zero (Fintype.linearIndependent_iff.mp hK_li ![1, 0, 0, 0] (by
    ext p; simp [Fin.sum_univ_four, hK0_vu, h0, tensorVecQ]) 0)
  have hK_eq : opKerQ h = Submodule.span ℂ ({E01, E10_11, tensorVecQ u (Pi.single 0 1), tensorVecQ v u} : Set (TwoQudit 3)) := by
    have hKv_sp : Submodule.span ℂ (Set.range Kv) = opKerQ h :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hK_mem i))
        (by rw [finrank_span_eq_card hK_li, hdimK]; simp)
    rw [← hKv_sp]; apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
      · rw [hK0_vu]; exact Submodule.subset_span (Or.inr (Or.inr (Or.inr rfl)))
      · rw [hK1_eq]; exact Submodule.subset_span (Or.inr (Or.inr (Or.inl rfl)))
      · rw [hK2_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))
      · rw [hK3_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inl rfl)))
    · rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl | rfl)
      · have : E01 = (w 0)⁻¹ • Kv 2 := by rw [hK2_eq, smul_smul, inv_mul_cancel₀ hw0_ne, one_smul]
        rw [this]; exact (Submodule.span ℂ (Set.range Kv)).smul_mem _ (Submodule.subset_span ⟨2, rfl⟩)
      · have : E10_11 = (w 1)⁻¹ • Kv 3 := by rw [hK3_eq, smul_smul, inv_mul_cancel₀ hw1_ne, one_smul]
        rw [this]; exact (Submodule.span ℂ (Set.range Kv)).smul_mem _ (Submodule.subset_span ⟨3, rfl⟩)
      · rw [← hK1_eq]; exact Submodule.subset_span ⟨1, rfl⟩
      · rw [← hK0_vu]; exact Submodule.subset_span ⟨0, rfl⟩
  exact nf2_d3_uv_ff h hdimK hdim3 u v hu2 hv_ne hK_eq

/-- **Hessenberg NF2 Closure (`α = e₀, β = e₁, γ = e₀ + e₁`, gauge `d₀ = g₁ = t₀ = e₀ = h₁ = f₀ = 0`)**:
    Closes ALL NF2 cases of `(4, 4, 3, 2, 1)` unconditionally over `ℂ`! -/
private lemma hessenberg_nf2_ff (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 4)
    (hdim3 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3))
    (R : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) (w : Fin 4 → ℂ)
    (hM_mem : ∀ (i : Fin 4), i ≠ 0 → ∀ (j : Fin 4), (fun p : Fin 3 × Fin 3 => (R p.2 * R p.1) i j) ∈ opKerQ h)
    (hK_mem : ∀ i : Fin 4, (fun p : Fin 3 × Fin 3 => ((R p.2 * R p.1) *ᵥ w) i) ∈ opKerQ h)
    (hK_li : LinearIndependent ℂ (fun i : Fin 4 => (fun p : Fin 3 × Fin 3 => ((R p.2 * R p.1) *ᵥ w) i)))
    (him_rk : ∀ c : Fin 4 → ℂ, (∀ a : Fin 3, ∀ j : Fin 4, ∑ i : Fin 4, c i * R a i j = 0) → c = 0)
    (hhess : ∀ a : Fin 3, R a 2 0 = 0 ∧ R a 3 0 = 0 ∧ R a 3 1 = 0)
    (hal : R 0 1 0 = 1 ∧ R 1 1 0 = 0 ∧ R 2 1 0 = 0)
    (hbe : R 0 2 1 = 0 ∧ R 1 2 1 = 1 ∧ R 2 2 1 = 0)
    (hga : R 0 3 2 = 1 ∧ R 1 3 2 = 1 ∧ R 2 3 2 = 0)
    (hgauge : R 0 1 1 = 0 ∧ R 1 2 2 = 0 ∧ R 0 3 3 = 0 ∧ R 0 1 2 = 0 ∧ R 1 2 3 = 0 ∧ R 0 1 3 = 0) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  classical
  let S : Submodule ℂ (Qudit 3) := Submodule.span ℂ {Pi.single (0 : Fin 3) (1 : ℂ), Pi.single 1 1}
  have hdimS : Module.finrank ℂ S = 2 := by
    have hli : LinearIndependent ℂ ![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), (Pi.single 1 1 : Qudit 3)] := by
      rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
      · simpa [Fin.sum_univ_two] using congr_fun hg 0
      · simpa [Fin.sum_univ_two] using congr_fun hg 1
    have hset : S = Submodule.span ℂ (Set.range ![(Pi.single (0 : Fin 3) (1 : ℂ) : Qudit 3), (Pi.single 1 1 : Qudit 3)]) := by
      dsimp only [S]; congr 1; exact range_vec2_ex _ _
    rw [hset, finrank_span_eq_card hli]; simp
  -- If `3 ≤ dim(K ⊓ S ⊗ S)`, instant Qubit-3 product state!
  by_cases hQ3 : 3 ≤ Module.finrank ℂ ↥(opKerQ h ⊓ tensorSubspace S S)
  · exact (qubit_subspace_dimK_ge_three_imp_prodState h S hdimS hQ3).2
  have hdim2 : Module.finrank ℂ ↥(opKerQ h ⊓ tensorSubspace S S) ≤ 2 := by omega
  let M (i j : Fin 4) : TwoQudit 3 := fun p => (R p.2 * R p.1) i j
  let Kv (i : Fin 4) : TwoQudit 3 := fun p => ((R p.2 * R p.1) *ᵥ w) i
  change LinearIndependent ℂ Kv at hK_li
  let p0 := R 0 0 0; let p1 := R 1 0 0; let p2 := R 2 0 0
  let q0 := R 0 0 1; let q1 := R 1 0 1; let q2 := R 2 0 1
  let r0 := R 0 0 2; let r1 := R 1 0 2; let r2 := R 2 0 2
  let s0 := R 0 0 3; let s1 := R 1 0 3; let s2 := R 2 0 3
  let d1 := R 1 1 1; let d2 := R 2 1 1
  let e1 := R 1 1 2; let e2 := R 2 1 2
  let f1 := R 1 1 3; let f2 := R 2 1 3
  let g0 := R 0 2 2; let g2 := R 2 2 2
  let h0 := R 0 2 3; let h2 := R 2 2 3
  let t1 := R 1 3 3; let t2 := R 2 3 3
  let E01 : TwoQudit 3 := fun p => if p = (0, 1) then 1 else 0
  let E10_11 : TwoQudit 3 := fun p => (if p = (1, 0) then 1 else 0) + (if p = (1, 1) then 1 else 0)
  have hM20 : M 2 0 = E01 := by
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
      simp [M, E01, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 1).1, (hhess 2).1,
        (hhess 0).2.1, (hhess 1).2.1, (hhess 2).2.1,
        hal.1, hal.2.1, hal.2.2, hbe.1, hbe.2.1, hbe.2.2]
  have hM31 : M 3 1 = E10_11 := by
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
      simp [M, E10_11, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2,
        (hhess 1).2.1, (hhess 1).2.2, (hhess 2).2.1, (hhess 2).2.2,
        hbe.1, hbe.2.1, hbe.2.2, hga.1, hga.2.1, hga.2.2]
  have hE01 : E01 ∈ opKerQ h := hM20 ▸ hM_mem 2 (by decide) 0
  have hE10_11 : E10_11 ∈ opKerQ h := hM31 ▸ hM_mem 3 (by decide) 1
  have hinS := fun Y hYK h02 h12 h20 h21 h22 =>
    nf2_in_S_eq (opKerQ h) S rfl hE01 hE10_11 hdim2 Y hYK h02 h12 h20 h21 h22
  have hcram := fun Ma Mb X hMa hMb hX p q hp hq =>
    nf2_cramer_all (opKerQ h) hdimK S rfl hE01 hE10_11 hdim2 Ma Mb X hMa hMb hX p q hp hq
  -- Step 1: Case `t2 ≠ 0` → forces `row 0 = g0*(g0 + t1) * row 2`, contradicting `him_rk`!
  by_cases ht2 : t2 ≠ 0
  · exact (hessenberg_nf2_t2_ne_false h hdimK R hM_mem him_rk hhess hal hbe hga hgauge S rfl hdim2 hE01 hE10_11 ht2).elim
  push Not at ht2
  -- Step 2: `t2 = 0`! Prove `g2 = 0`, `d2 = 0`, `g0 = 0`, `t1 = 0`, `d1 = 0`!
  have hdet0 : ∀ (X0 X1 X2 : TwoQudit 3), X0 ∈ opKerQ h → X1 ∈ opKerQ h → X2 ∈ opKerQ h →
      ∀ (p0' p1' p2' : Fin 3 × Fin 3),
      (p0'.1 = 2 ∨ p0'.2 = 2) → (p1'.1 = 2 ∨ p1'.2 = 2) → (p2'.1 = 2 ∨ p2'.2 = 2) →
      (Matrix.of fun i j : Fin 3 => (![X0, X1, X2] j) (![p0', p1', p2'] i)).det = 0 :=
    fun X0 X1 X2 hX0 hX1 hX2 p0' p1' p2' hp0 hp1 hp2 => by
    have hli2 : LinearIndependent ℂ ![E01, E10_11] := by
      rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
      · simpa [Fin.sum_univ_two, E01, E10_11] using congr_fun hg (0, 1)
      · simpa [Fin.sum_univ_two, E01, E10_11] using congr_fun hg (1, 0)
    have hE01_z : ∀ x : Fin 3 × Fin 3, x.1 = 2 ∨ x.2 = 2 → E01 x = 0 := by
      rintro ⟨a, b⟩ (h | h) <;> dsimp only at h <;> subst h <;> simp [E01]
    have hE10_z : ∀ x : Fin 3 × Fin 3, x.1 = 2 ∨ x.2 = 2 → E10_11 x = 0 := by
      rintro ⟨a, b⟩ (h | h) <;> dsimp only at h <;> subst h <;> simp [E10_11]
    exact det3_eq_zero_of_dim4_two_outside (opKerQ h) hdimK E01 E10_11 hE01 hE10_11 hli2 p0' p1' p2'
      ⟨hE01_z p0' hp0, hE01_z p1' hp1, hE01_z p2' hp2⟩ ⟨hE10_z p0' hp0, hE10_z p1' hp1, hE10_z p2' hp2⟩
      X0 X1 X2 hX0 hX1 hX2
  have hg2 : g2 = 0 := by
    have hd := hdet0 (M 3 2) (M 2 1) (M 2 2) (hM_mem 3 (by decide) 2) (hM_mem 2 (by decide) 1) (hM_mem 2 (by decide) 2)
      (2, 0) (1, 2) (2, 2) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
    rw [Matrix.det_fin_three] at hd
    simp only [Matrix.of_apply, vec3_0, vec3_1, vec3_2,
      M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2,
      (hhess 1).2.2, (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
      hbe.1, hbe.2.1, hbe.2.2, hga.1, hga.2.1, hga.2.2, hgauge.2.1, hgauge.2.2.1, 
      show R 2 3 3 = 0 from ht2] at hd
    exact mul_self_eq_zero.mp (mul_self_eq_zero.mp (show (g2 * g2) * (g2 * g2) = 0 by dsimp [g2]; linear_combination hd))
  have hd2 : d2 = 0 := by
    have hd := hdet0 (M 1 0) (M 2 1) (M 1 1) (hM_mem 1 (by decide) 0) (hM_mem 2 (by decide) 1) (hM_mem 1 (by decide) 1)
      (0, 2) (2, 1) (2, 2) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
    rw [Matrix.det_fin_three] at hd
    simp only [Matrix.of_apply, vec3_0, vec3_1, vec3_2,
      M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2,
      (hhess 1).1, (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
      hal.1, hal.2.1, hal.2.2, hbe.1, hbe.2.1, hbe.2.2, 
      hgauge.1, hgauge.2.1, hgauge.2.2.2.2.1, 
      show R 2 2 2 = 0 from hg2] at hd
    exact mul_self_eq_zero.mp (mul_self_eq_zero.mp (show (d2 * d2) * (d2 * d2) = 0 by dsimp [d2]; linear_combination hd))
  have hg0_t1 : g0 = 0 ∧ t1 = 0 := by
    have hin := hinS (M 3 2) (hM_mem 3 (by decide) 2)
      (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).2.1, (hhess 2).2.2, hga.1, hga.2.2, show R 2 3 3 = 0 from ht2])
      (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).2.1, (hhess 2).2.2, hga.2.1, hga.2.2, show R 2 3 3 = 0 from ht2])
      (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, hga.1, hga.2.2, show R 2 2 2 = 0 from hg2])
      (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 1).2.1, (hhess 1).2.2, hga.2.1, hga.2.2, show R 2 2 2 = 0 from hg2])
      (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).2.1, (hhess 2).2.2, hga.2.2])
    simp only [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, (hhess 1).2.1, (hhess 1).2.2,
      hga.1, hga.2.1, hgauge.2.1, hgauge.2.2.1] at hin
    exact ⟨by simpa [g0] using hin.1, by simpa [t1] using hin.2.symm⟩
  obtain ⟨hg0, ht1⟩ := hg0_t1
  have hd1 : d1 = 0 := by
    have hin := hinS (M 2 1) (hM_mem 2 (by decide) 1)
      (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).1, (hhess 0).2.2, hbe.2.2, hgauge.1, show R 2 2 2 = 0 from hg2])
      (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).1, (hhess 1).2.2, hbe.2.2, show R 2 2 2 = 0 from hg2])
      (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 2).2.2, hbe.1, show R 0 2 2 = 0 from hg0])
      (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 1).1, (hhess 2).2.2, hbe.2.1, hgauge.2.1, show R 2 1 1 = 0 from hd2])
      (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).1, (hhess 2).2.2, hbe.2.2, show R 2 2 2 = 0 from hg2])
    simp only [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 1).1, (hhess 1).2.2, hbe.1, hbe.2.1,
      hgauge.1, hgauge.2.1, show R 0 2 2 = 0 from hg0] at hin
    simpa [d1] using hin.2.symm
  -- Step 3: Split on `h2 ≠ 0` → `row 0 = e1 * row 2`, contradicting `him_rk`!
  by_cases hh2 : h2 ≠ 0
  · exact (hessenberg_nf2_h2_ne_false h hdimK R hM_mem him_rk hhess hal hbe hga hgauge S rfl hdim2 hE01 hE10_11 ht2 hg2 hd2 hg0 ht1 hd1 hh2).elim
  push Not at hh2
  -- Step 4: `h2 = 0` ⇒ `h0 = 0` (from `M 3 3` inside `S ⊗ S`)!
  have hh0 : h0 = 0 := by
    have hin := hinS (M 3 3) (hM_mem 3 (by decide) 3)
      (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).2.1, (hhess 2).2.2, hga.2.2, show R 2 3 3 = 0 from ht2])
      (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).2.1, (hhess 2).2.2, hga.2.2, show R 2 3 3 = 0 from ht2])
      (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, hga.1, show R 2 2 3 = 0 from hh2, show R 2 3 3 = 0 from ht2])
      (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 1).2.1, (hhess 1).2.2, hga.2.1, show R 2 2 3 = 0 from hh2, show R 2 3 3 = 0 from ht2])
      (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).2.1, (hhess 2).2.2, hga.2.2, show R 2 3 3 = 0 from ht2])
    simp only [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.1, (hhess 0).2.2, hga.1, hgauge.2.2.1] at hin
    simpa [h0] using hin.1
  -- NOW `d = g = h = t = 0`! Check `det(M 1 2, M 1 1, M 2 2)` on `(0,2), (1,2), (2,1)` = `f2 * e2^2 = 0`!
  have hf2e2 : f2 * e2 ^ 2 = 0 := by
    have hd := hdet0 (M 1 2) (M 1 1) (M 2 2) (hM_mem 1 (by decide) 2) (hM_mem 1 (by decide) 1) (hM_mem 2 (by decide) 2)
      (0, 2) (1, 2) (2, 1) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
    rw [Matrix.det_fin_three] at hd
    simp only [Matrix.of_apply, vec3_0, vec3_1, vec3_2,
      M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.2,
      (hhess 1).1, (hhess 1).2.2, (hhess 2).1, (hhess 2).2.2,
      hal.2.1, hal.2.2, hbe.1, hbe.2.1, hbe.2.2, hga.1, hga.2.1, hga.2.2,
      hgauge.1, hgauge.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.1, 
      show R 1 1 1 = 0 from hd1, show R 2 1 1 = 0 from hd2, show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2,
      show R 2 2 3 = 0 from hh2] at hd
    dsimp [f2, e2]; linear_combination hd
  -- Split into D1 (`e2 ≠ 0, f2 = 0`), D2 (`e2 = 0, f2 ≠ 0`), D3 (`e2 = f2 = 0`)!
  by_cases he2 : e2 ≠ 0
  · -- Subcase D1 (`e2 ≠ 0, f2 = 0`): `f1 = 0`, `p = r = s = 0` ⇒ `E00 ∈ K` OR `Kv 0 ∥ Kv 2`!
    have hf2 : f2 = 0 := (mul_eq_zero.mp hf2e2).resolve_right (pow_ne_zero 2 he2)
    have hf1 : f1 = 0 := by
      have hin := hinS (M 2 3) (hM_mem 2 (by decide) 3)
        (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).1, hbe.2.2, show R 0 2 3 = 0 from hh0, show R 2 2 2 = 0 from hg2, show R 2 2 3 = 0 from hh2])
        (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).1, hbe.2.2, hgauge.2.2.2.2.1, show R 1 3 3 = 0 from ht1, show R 2 2 3 = 0 from hh2])
        (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, hbe.1, show R 0 2 2 = 0 from hg0, show R 2 2 3 = 0 from hh2, show R 2 3 3 = 0 from ht2])
        (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 1).1, hbe.2.1, hgauge.2.1, hgauge.2.2.2.2.1, show R 2 1 3 = 0 from hf2])
        (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).1, hbe.2.2, show R 2 2 2 = 0 from hg2, show R 2 2 3 = 0 from hh2, show R 2 3 3 = 0 from ht2])
      simp only [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 1).1, hbe.1, hbe.2.1,
        hgauge.2.1, hgauge.2.2.2.2.1, show R 0 2 3 = 0 from hh0, show R 1 3 3 = 0 from ht1] at hin
      simpa [f1] using hin.2.symm
    have hcr := fun X hX =>
      hcram (M 1 1) (M 2 2) X (hM_mem 1 (by decide) 1) (hM_mem 2 (by decide) 2) hX
        (1, 2) (2, 1) (Or.inr rfl) (Or.inl rfl)
    have hm11_12 : M 1 1 (1, 2) = e2 := by
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 1).2.2, hal.2.2, hbe.2.1, show R 2 1 1 = 0 from hd2, e2]
    have hm11_21 : M 1 1 (2, 1) = 0 := by
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).2.2, hal.2.1, hbe.2.2, show R 1 1 1 = 0 from hd1, show R 2 1 1 = 0 from hd2]
    have hm22_12 : M 2 2 (1, 2) = 0 := by
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).1, hbe.2.2, hga.2.1, hgauge.2.1, show R 2 2 3 = 0 from hh2]
    have hm22_21 : M 2 2 (2, 1) = e2 := by
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 1).1, hbe.2.1, hga.2.2, hgauge.2.1, hgauge.2.2.2.2.1, e2]
    have hkill_0 : ∀ j : Fin 4, j ≠ 1 → ∀ a : Fin 3, R a 0 j = 0 := fun j hj a => by
      have h1 := hcr (M 1 j) (hM_mem 1 (by decide) j)
      have h12 : M 1 j (1, 2) = 0 := by
        fin_cases j
        · simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 1).1, (hhess 1).2.1, hal.2.1, hal.2.2, show R 2 1 1 = 0 from hd2]
        · exact absurd rfl hj
        · simp [M, Matrix.mul_apply, Fin.sum_univ_four, hal.2.2, hga.2.1, hgauge.2.1, show R 2 1 1 = 0 from hd2, show R 2 1 3 = 0 from hf2]
        · simp [M, Matrix.mul_apply, Fin.sum_univ_four, hal.2.2, hgauge.2.2.2.2.1, show R 2 1 1 = 0 from hd2, show R 1 3 3 = 0 from ht1, show R 2 1 3 = 0 from hf2]
      have h21 : M 1 j (2, 1) = 0 := by
        fin_cases j
        · simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).1, (hhess 2).2.1, hal.2.1, hal.2.2, show R 1 1 1 = 0 from hd1]
        · exact absurd rfl hj
        · simp [M, Matrix.mul_apply, Fin.sum_univ_four, hal.2.1, hga.2.2, show R 1 1 1 = 0 from hd1, show R 2 2 2 = 0 from hg2]
        · simp [M, Matrix.mul_apply, Fin.sum_univ_four, hal.2.1, show R 1 1 1 = 0 from hd1, show R 2 2 3 = 0 from hh2, show R 2 3 3 = 0 from ht2]
      rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
      · have h0 := h1.2.1
        have hM00 : M 1 j (0, 0) = R 0 0 j := by
          fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, hal.1, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2]
        simp only [hm11_12, hm11_21, hm22_12, hm22_21, h12, h21, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hM00] at h0
        exact (mul_eq_zero.mp (show e2 ^ 2 * R 0 0 j = 0 by linear_combination h0)).resolve_left (pow_ne_zero 2 he2)
      · have h0 := h1.2.2
        have hM10 : M 1 j (1, 0) = R 1 0 j := by
          fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four, hal.1, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2]
        have hM11 : M 1 j (1, 1) = 0 := by
          fin_cases j
          · simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 1).1, (hhess 1).2.1, hal.2.1, show R 1 1 1 = 0 from hd1]
          · exact absurd rfl hj
          · simp [M, Matrix.mul_apply, Fin.sum_univ_four, hal.2.1, hga.2.1, hgauge.2.1, show R 1 1 1 = 0 from hd1, show R 1 1 3 = 0 from hf1]
          · simp [M, Matrix.mul_apply, Fin.sum_univ_four, hal.2.1, hgauge.2.2.2.2.1, show R 1 1 1 = 0 from hd1, show R 1 3 3 = 0 from ht1, show R 1 1 3 = 0 from hf1]
        simp only [hm11_12, hm11_21, hm22_12, hm22_21, h12, h21, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hM10, hM11] at h0
        exact (mul_eq_zero.mp (show e2 ^ 2 * R 1 0 j = 0 by linear_combination h0)).resolve_left (pow_ne_zero 2 he2)
      · have h0 := h1.1 (2, 0) (Or.inl rfl)
        have hM20 : M 1 j (2, 0) = R 2 0 j := by
          fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four, hal.1, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2]
        simp only [hm11_12, hm11_21, hm22_12, hm22_21, h12, h21, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hM20] at h0
        exact (mul_eq_zero.mp (show e2 ^ 2 * R 2 0 j = 0 by linear_combination h0)).resolve_left (pow_ne_zero 2 he2)
    -- Compute `Kv 0` and `Kv 2` just like NF1 C2b!
    have hK0_val : ∀ a b : Fin 3, Kv 0 (a, b) = R b 0 1 * (if a = 0 then w 0 else if a = 1 then e1 * w 2 else e2 * w 2) := fun a b => by
      fin_cases a <;> fin_cases b <;>
        simp [Kv, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_four,
          (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2, (hhess 1).1, (hhess 1).2.1, (hhess 1).2.2, (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
          hal.1, hal.2.1, hal.2.2, hbe.1, hbe.2.1, hbe.2.2, hga.1, hga.2.1, hga.2.2,
          hgauge.1, hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.1, hgauge.2.2.2.2.2,
          show R 1 1 1 = 0 from hd1, show R 2 1 1 = 0 from hd2, show R 1 1 3 = 0 from hf1, show R 2 1 3 = 0 from hf2,
          show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2, show R 0 2 3 = 0 from hh0, show R 2 2 3 = 0 from hh2,
          show R 1 3 3 = 0 from ht1, show R 2 3 3 = 0 from ht2,
          hkill_0 0 (by decide) 0, hkill_0 0 (by decide) 1, hkill_0 0 (by decide) 2,
          hkill_0 2 (by decide) 0, hkill_0 2 (by decide) 1, hkill_0 2 (by decide) 2,
          hkill_0 3 (by decide) 0, hkill_0 3 (by decide) 1, hkill_0 3 (by decide) 2, e1, e2] <;> ring
    have hK2_val : ∀ a b : Fin 3, Kv 2 (a, b) =
        (if (a, b) = (0, 1) then w 0 else if (a, b) = (1, 1) then e1 * w 2 else if (a, b) = (2, 1) then e2 * w 2 else 0) := fun a b => by
      fin_cases a <;> fin_cases b <;>
        simp [Kv, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_four,
          (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2, (hhess 1).1, (hhess 1).2.1, (hhess 1).2.2, (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
          hal.1, hal.2.1, hal.2.2, hbe.1, hbe.2.1, hbe.2.2, hga.1, hga.2.1, hga.2.2,
          hgauge.1, hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.1, hgauge.2.2.2.2.2,
          show R 1 1 1 = 0 from hd1, show R 2 1 1 = 0 from hd2, show R 1 1 3 = 0 from hf1, show R 2 1 3 = 0 from hf2,
          show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2, show R 0 2 3 = 0 from hh0, show R 2 2 3 = 0 from hh2,
          show R 1 3 3 = 0 from ht1, show R 2 3 3 = 0 from ht2, e1, e2]
    have hcrK0 := hcr (Kv 0) (hK_mem 0)
    have hq2w0 : q2 * w 0 = 0 := by
      have h1 := hcrK0.1 (0, 2) (Or.inr rfl)
      have hm11_02 : M 1 1 (0, 2) = 0 := by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.2, hal.2.2, hbe.1, hgauge.1, show R 2 1 1 = 0 from hd2]
      have hm22_02 : M 2 2 (0, 2) = 0 := by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).1, hbe.2.2, hga.1, show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2, show R 2 2 3 = 0 from hh2]
      simp only [hm11_12, hm11_21, hm22_12, hm22_21, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hm11_02, hm22_02, hK0_val 0 2, Fin.reduceEq, ite_true, ite_false] at h1
      exact (mul_eq_zero.mp (show e2 ^ 2 * (q2 * w 0) = 0 by dsimp [q2]; linear_combination h1)).resolve_left (pow_ne_zero 2 he2)
    have hq2w2 : q2 * w 2 = 0 := by
      have h1 := hcrK0.1 (2, 2) (Or.inl rfl)
      have hm11_22 : M 1 1 (2, 2) = 0 := by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).2.2, hal.2.2, hbe.2.2, show R 2 1 1 = 0 from hd2]
      have hm22_22 : M 2 2 (2, 2) = 0 := by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).1, hbe.2.2, hga.2.2, show R 2 2 2 = 0 from hg2]
      simp only [hm11_12, hm11_21, hm22_12, hm22_21, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hm11_22, hm22_22, hK0_val 2 2, Fin.reduceEq, ite_false] at h1
      exact (mul_eq_zero.mp (show e2 ^ 3 * (q2 * w 2) = 0 by dsimp [q2]; linear_combination h1)).resolve_left (pow_ne_zero 3 he2)
    by_cases hq2 : q2 ≠ 0
    · exfalso
      have hw0 : w 0 = 0 := (mul_eq_zero.mp hq2w0).resolve_left hq2
      have hw2 : w 2 = 0 := (mul_eq_zero.mp hq2w2).resolve_left hq2
      have hK0_0 : Kv 0 = 0 := by ext ⟨a, b⟩; rw [hK0_val]; fin_cases a <;> simp [hw0, hw2]
      exact one_ne_zero (Fintype.linearIndependent_iff.mp hK_li ![1, 0, 0, 0] (by
        ext p; simp only [Fin.sum_univ_four, vec4_0, vec4_1, vec4_2, vec4_3, one_smul, zero_smul, add_zero, Pi.zero_apply]
        exact congr_fun hK0_0 p) 0)
    push Not at hq2
    have hq0w2 : q0 * w 2 = 0 := by
      have h1 := hcrK0.1 (2, 0) (Or.inl rfl)
      have hm11_20 : M 1 1 (2, 0) = 0 := by
        simp [M, Matrix.mul_apply, Fin.sum_univ_four, hal.1, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2, show R 2 0 1 = 0 from hq2]
      have hm22_20 : M 2 2 (2, 0) = 0 := by
        simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, hbe.1, hga.2.2, show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2]
      simp only [hm11_12, hm11_21, hm22_12, hm22_21, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hm11_20, hm22_20, hK0_val 2 0, Fin.reduceEq, ite_false] at h1
      exact (mul_eq_zero.mp (show e2 ^ 3 * (q0 * w 2) = 0 by dsimp [q0]; linear_combination h1)).resolve_left (pow_ne_zero 3 he2)
    by_cases hw2 : w 2 = 0
    · have hq0w0_ne : q0 * w 0 ≠ 0 := fun h0 => by
        have hdep : Kv 0 - q1 • Kv 2 = 0 := by
          ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
            simp [hK0_val, hK2_val, hw2, show R 2 0 1 = 0 from hq2, show R 0 0 1 = q0 from rfl, show R 1 0 1 = q1 from rfl, h0]
        exact one_ne_zero (Fintype.linearIndependent_iff.mp hK_li ![1, 0, -q1, 0] (by
          ext p; have hp' := congr_fun hdep p
          simp only [Fin.sum_univ_four, vec4_0, vec4_1, vec4_2, vec4_3, one_smul, zero_smul, add_zero, 
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          simp only [Kv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp'
          linear_combination hp') 0)
      have h00 : tensorVecQ (Pi.single 0 1) (Pi.single 0 1) ∈ opKerQ h := by
        have heq : tensorVecQ (Pi.single 0 1) (Pi.single 0 1) = (q0 * w 0)⁻¹ • (Kv 0 - q1 • Kv 2) := by
          ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
            simp [tensorVecQ, hK0_val, hK2_val, hw2, show R 2 0 1 = 0 from hq2, show R 0 0 1 = q0 from rfl,
              show R 1 0 1 = q1 from rfl]; field_simp [left_ne_zero_of_mul hq0w0_ne, right_ne_zero_of_mul hq0w0_ne]
        rw [heq]; exact (opKerQ h).smul_mem _ ((opKerQ h).sub_mem (hK_mem 0) ((opKerQ h).smul_mem _ (hK_mem 2)))
      exact (prodStateQ_ff_all_geometries h ⟨Pi.single 0 1, fun h0 => by have := congr_fun h0 0; simp at this, h00⟩).1
    · exfalso
      have hq0 : q0 = 0 := (mul_eq_zero.mp hq0w2).resolve_right hw2
      have hdep : Kv 0 - q1 • Kv 2 = 0 := by
        ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
          simp [hK0_val, hK2_val, show R 0 0 1 = 0 from hq0, show R 2 0 1 = 0 from hq2, show R 1 0 1 = q1 from rfl]
      exact one_ne_zero (Fintype.linearIndependent_iff.mp hK_li ![1, 0, -q1, 0] (by
        ext p; have hp' := congr_fun hdep p
        simp only [Fin.sum_univ_four, vec4_0, vec4_1, vec4_2, vec4_3, one_smul, zero_smul, add_zero, 
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        simp only [Kv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp'
        linear_combination hp') 0)
  push Not at he2
  -- Now `e2 = 0` ⇒ `e1 = 0` (from `M 2 2` inside `S ⊗ S`)!
  have he1 : e1 = 0 := by
    have hin := hinS (M 2 2) (hM_mem 2 (by decide) 2)
      (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).1, hbe.2.2, hga.1, show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2, show R 2 2 3 = 0 from hh2])
      (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).1, hbe.2.2, hga.2.1, hgauge.2.1, show R 2 2 3 = 0 from hh2])
      (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, hbe.1, hga.2.2, show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2])
      (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 1).1, hbe.2.1, hga.2.2, hgauge.2.1, hgauge.2.2.2.2.1, show R 2 1 2 = 0 from he2])
      (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).1, hbe.2.2, hga.2.2, show R 2 2 2 = 0 from hg2])
    simp only [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 1).1, hbe.1, hbe.2.1,
      hga.1, hga.2.1, hgauge.2.1, hgauge.2.2.2.2.1, show R 0 2 2 = 0 from hg0, show R 0 2 3 = 0 from hh0] at hin
    simpa [e1] using hin.2.symm
  -- Split on `f2 ≠ 0` (`D2`) vs `f2 = 0` (`D3`)!
  by_cases hf2 : f2 ≠ 0
  · -- Subcase D2 (`e1 = e2 = 0, f2 ≠ 0`): `p = q = s = 0` ⇒ `Kv 0 = r0 • Kv 3`, contradicting `hK_li`!
    exfalso
    have hcr := fun X hX =>
      hcram (M 1 2) (M 2 3) X (hM_mem 1 (by decide) 2) (hM_mem 2 (by decide) 3) hX
        (0, 2) (2, 1) (Or.inr rfl) (Or.inl rfl)
    have hm12_02 : M 1 2 (0, 2) = f2 := by
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, hal.2.2, hga.1, show R 2 1 1 = 0 from hd2, show R 2 1 2 = 0 from he2, f2]
    have hm12_21 : M 1 2 (2, 1) = 0 := by
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, hal.2.1, hga.2.2, show R 1 1 1 = 0 from hd1, show R 2 2 2 = 0 from hg2]
    have hm23_02 : M 2 3 (0, 2) = 0 := by
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).1, hbe.2.2, show R 0 2 3 = 0 from hh0, show R 2 2 2 = 0 from hg2, show R 2 2 3 = 0 from hh2]
    have hm23_21 : M 2 3 (2, 1) = f2 := by
      simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 1).1, hbe.2.1, hgauge.2.1, hgauge.2.2.2.2.1, f2]
    have hkill_0 : ∀ j : Fin 4, j ≠ 2 → ∀ a : Fin 3, R a 0 j = 0 := fun j hj a => by
      have h1 := hcr (M 1 j) (hM_mem 1 (by decide) j)
      have h02 : M 1 j (0, 2) = 0 := by
        fin_cases j
        · simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, hal.1, hal.2.2, show R 2 1 1 = 0 from hd2]
        · simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).2.2, hal.2.2, hbe.1, hgauge.1, show R 2 1 1 = 0 from hd2]
        · exact absurd rfl hj
        · simp [M, Matrix.mul_apply, Fin.sum_univ_four, hal.2.2, hgauge.2.2.1, show R 2 1 1 = 0 from hd2, show R 2 1 2 = 0 from he2]
      have h21 : M 1 j (2, 1) = 0 := by
        fin_cases j
        · simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).1, (hhess 2).2.1, hal.2.1, hal.2.2, show R 1 1 1 = 0 from hd1]
        · simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).2.2, hal.2.1, hbe.2.2, show R 1 1 1 = 0 from hd1, show R 2 1 1 = 0 from hd2]
        · exact absurd rfl hj
        · simp [M, Matrix.mul_apply, Fin.sum_univ_four, hal.2.1, show R 1 1 1 = 0 from hd1, show R 2 2 3 = 0 from hh2, show R 2 3 3 = 0 from ht2]
      rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
      · have h0 := h1.2.1
        have hM00 : M 1 j (0, 0) = R 0 0 j := by
          fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 0).2.1, hal.1, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2]
        simp only [hm12_02, hm12_21, hm23_02, hm23_21, h02, h21, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hM00] at h0
        exact (mul_eq_zero.mp (show f2 ^ 2 * R 0 0 j = 0 by linear_combination h0)).resolve_left (pow_ne_zero 2 hf2)
      · have h0 := h1.2.2
        have hM10 : M 1 j (1, 0) = R 1 0 j := by
          fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four, hal.1, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2]
        have hM11 : M 1 j (1, 1) = 0 := by
          fin_cases j
          · simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 1).1, (hhess 1).2.1, hal.2.1, show R 1 1 1 = 0 from hd1]
          · simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 1).2.2, hal.2.1, hbe.2.1, show R 1 1 1 = 0 from hd1, show R 1 1 2 = 0 from he1]
          · exact absurd rfl hj
          · simp [M, Matrix.mul_apply, Fin.sum_univ_four, hal.2.1, hgauge.2.2.2.2.1, show R 1 1 1 = 0 from hd1, show R 1 3 3 = 0 from ht1]
        simp only [hm12_02, hm12_21, hm23_02, hm23_21, h02, h21, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hM10, hM11] at h0
        exact (mul_eq_zero.mp (show f2 ^ 2 * R 1 0 j = 0 by linear_combination h0)).resolve_left (pow_ne_zero 2 hf2)
      · have h0 := h1.1 (2, 0) (Or.inl rfl)
        have hM20 : M 1 j (2, 0) = R 2 0 j := by
          fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four, hal.1, hgauge.1, hgauge.2.2.2.1, hgauge.2.2.2.2.2]
        simp only [hm12_02, hm12_21, hm23_02, hm23_21, h02, h21, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hM20] at h0
        exact (mul_eq_zero.mp (show f2 ^ 2 * R 2 0 j = 0 by linear_combination h0)).resolve_left (pow_ne_zero 2 hf2)
    have hK0_val : ∀ a b : Fin 3, Kv 0 (a, b) = if a = 1 then R b 0 2 * w 1 else 0 := fun a b => by
      fin_cases a <;> fin_cases b <;>
        simp [Kv, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_four,
          (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2, (hhess 1).1, (hhess 1).2.1, (hhess 1).2.2, (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
          hal.1, hal.2.1, hal.2.2, hbe.1, hbe.2.1, hbe.2.2, hga.1, hga.2.1, hga.2.2,
          hgauge.1, hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.1, hgauge.2.2.2.2.1, hgauge.2.2.2.2.2,
          show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2, show R 0 2 3 = 0 from hh0, show R 2 2 3 = 0 from hh2,
          hkill_0 0 (by decide) 0, hkill_0 0 (by decide) 1, hkill_0 0 (by decide) 2,
          hkill_0 1 (by decide) 0, hkill_0 1 (by decide) 1, hkill_0 1 (by decide) 2,
          hkill_0 3 (by decide) 0, hkill_0 3 (by decide) 1, hkill_0 3 (by decide) 2]
    have hK3_val : ∀ a b : Fin 3, Kv 3 (a, b) = if a = 1 ∧ (b = 0 ∨ b = 1) then w 1 else 0 := fun a b => by
      fin_cases a <;> fin_cases b <;>
        simp [Kv, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_four,
          (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2, (hhess 1).1, (hhess 1).2.1, (hhess 1).2.2,
          (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2,
          hbe.1, hbe.2.1, hbe.2.2, hga.1, hga.2.1, hga.2.2, hgauge.2.1, hgauge.2.2.1, hgauge.2.2.2.2.1,
          show R 0 2 2 = 0 from hg0, show R 2 2 2 = 0 from hg2, show R 0 2 3 = 0 from hh0, show R 2 2 3 = 0 from hh2,
          show R 1 3 3 = 0 from ht1, show R 2 3 3 = 0 from ht2]
    have hcrK0 := hcr (Kv 0) (hK_mem 0)
    have hr2w1 : R 2 0 2 * w 1 = 0 := by
      have h1 := hcrK0.1 (1, 2) (Or.inr rfl)
      simp only [hm12_02, hm12_21, hm23_02, hm23_21, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        hK0_val 0 2, hK0_val 2 1, hK0_val 1 2, Fin.reduceEq, ite_false, ite_true, mul_zero, zero_mul, sub_zero] at h1
      exact (mul_eq_zero.mp (show f2 ^ 2 * (R 2 0 2 * w 1) = 0 by linear_combination h1)).resolve_left (pow_ne_zero 2 hf2)
    have hr01 : R 0 0 2 * w 1 = R 1 0 2 * w 1 := by
      have h1 := hcrK0.2.2
      simp only [hm12_02, hm12_21, hm23_02, hm23_21, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        hK0_val 0 2, hK0_val 2 1, hK0_val 1 0, hK0_val 1 1, Fin.reduceEq, ite_false, ite_true, mul_zero, zero_mul, sub_zero] at h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp (show f2 ^ 2 * (R 0 0 2 * w 1 - R 1 0 2 * w 1) = 0 by linear_combination h1)).resolve_left (pow_ne_zero 2 hf2))
    have hdep : Kv 0 - r0 • Kv 3 = 0 := by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [hK0_val, hK3_val, hr2w1, hr01, r0]
    exact one_ne_zero (Fintype.linearIndependent_iff.mp hK_li ![1, 0, 0, -r0] (by
      ext p; have hp' := congr_fun hdep p
      simp only [Fin.sum_univ_four, vec4_0, vec4_1, vec4_2, vec4_3, one_smul, zero_smul, add_zero, 
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp'
      linear_combination hp') 0)
  push Not at hf2
  -- Subcase D3 (`e1 = e2 = f2 = 0` ⇒ `f1 = 0`, ALL of `d = e = f = g = h = t = 0`)!
  have hf1 : f1 = 0 := by
    have hin := hinS (M 2 3) (hM_mem 2 (by decide) 3)
      (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).1, hbe.2.2, show R 0 2 3 = 0 from hh0, show R 2 2 2 = 0 from hg2, show R 2 2 3 = 0 from hh2])
      (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).1, hbe.2.2, hgauge.2.2.2.2.1, show R 1 3 3 = 0 from ht1, show R 2 2 3 = 0 from hh2])
      (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, hbe.1, show R 0 2 2 = 0 from hg0, show R 2 2 3 = 0 from hh2, show R 2 3 3 = 0 from ht2])
      (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 1).1, hbe.2.1, hgauge.2.1, hgauge.2.2.2.2.1, show R 2 1 3 = 0 from hf2])
      (by simp [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 2).1, hbe.2.2, show R 2 2 2 = 0 from hg2, show R 2 2 3 = 0 from hh2, show R 2 3 3 = 0 from ht2])
    simp only [M, Matrix.mul_apply, Fin.sum_univ_four, (hhess 0).1, (hhess 1).1, hbe.1, hbe.2.1,
      hgauge.2.1, hgauge.2.2.2.2.1, show R 0 2 3 = 0 from hh0, show R 1 3 3 = 0 from ht1] at hin
    simpa [f1] using hin.2.symm
  exact hessenberg_nf2_d3_ff h hdimK hdim3 R w hM_mem hK_mem hK_li hhess hal hbe hga hgauge
    hinS hd1 hd2 he1 he2 hf1 hf2 hg0 hg2 hh0 hh2 ht1 ht2


/-! #### Part 4D: Upper-Triangular Gauge, Physical Basis Change, Bijective `L_z` Flag Closure & Flagship Rank-5 Cutoff `= 6` -/

/-- General invertible upper-triangular conjugation `R' a = U * R a * V`, `w' = U *ᵥ w` preserving
    all Hessenberg invariants (`hM_mem`, `hK_mem`, `hK_li`, `him_rk`, `hhess`) and scaling subdiagonals! -/
private lemma hessenberg_upper_conj (h : TwoQuditOp 3)
    (R : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) (w : Fin 4 → ℂ)
    (hM_mem : ∀ (i : Fin 4), i ≠ 0 → ∀ (j : Fin 4), (fun p : Fin 3 × Fin 3 => (R p.2 * R p.1) i j) ∈ opKerQ h)
    (hK_mem : ∀ i : Fin 4, (fun p : Fin 3 × Fin 3 => ((R p.2 * R p.1) *ᵥ w) i) ∈ opKerQ h)
    (hK_li : LinearIndependent ℂ (fun i : Fin 4 => (fun p : Fin 3 × Fin 3 => ((R p.2 * R p.1) *ᵥ w) i)))
    (him_rk : ∀ c : Fin 4 → ℂ, (∀ a : Fin 3, ∀ j : Fin 4, ∑ i : Fin 4, c i * R a i j = 0) → c = 0)
    (hhess : ∀ a : Fin 3, R a 2 0 = 0 ∧ R a 3 0 = 0 ∧ R a 3 1 = 0)
    (U V : Matrix (Fin 4) (Fin 4) ℂ) (hUV : U * V = 1) (hVU : V * U = 1)
    (hU_up : ∀ i j : Fin 4, j < i → U i j = 0)
    (hV_up : ∀ i j : Fin 4, j < i → V i j = 0) :
    let R' : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ := fun a => U * R a * V
    let w' : Fin 4 → ℂ := U *ᵥ w
    (∀ (i : Fin 4), i ≠ 0 → ∀ (j : Fin 4), (fun p : Fin 3 × Fin 3 => (R' p.2 * R' p.1) i j) ∈ opKerQ h) ∧
    (∀ i : Fin 4, (fun p : Fin 3 × Fin 3 => ((R' p.2 * R' p.1) *ᵥ w') i) ∈ opKerQ h) ∧
    LinearIndependent ℂ (fun i : Fin 4 => (fun p : Fin 3 × Fin 3 => ((R' p.2 * R' p.1) *ᵥ w') i)) ∧
    (∀ c : Fin 4 → ℂ, (∀ a : Fin 3, ∀ j : Fin 4, ∑ i : Fin 4, c i * R' a i j = 0) → c = 0) ∧
    (∀ a : Fin 3, R' a 2 0 = 0 ∧ R' a 3 0 = 0 ∧ R' a 3 1 = 0) ∧
    (∀ a : Fin 3, R' a 1 0 = U 1 1 * R a 1 0 * V 0 0 ∧
                  R' a 2 1 = U 2 2 * R a 2 1 * V 1 1 ∧
                  R' a 3 2 = U 3 3 * R a 3 2 * V 2 2) := by
  intro R' w'
  have hprod : ∀ a b : Fin 3, R' b * R' a = U * (R b * R a) * V := fun a b => by
    change (U * R b * V) * (U * R a * V) = U * (R b * R a) * V
    calc (U * R b * V) * (U * R a * V)
        = U * R b * (V * U) * R a * V := by simp only [Matrix.mul_assoc]
      _ = U * (R b * R a) * V := by rw [hVU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hprod_w : ∀ a b : Fin 3, (R' b * R' a) *ᵥ w' = U *ᵥ ((R b * R a) *ᵥ w) := fun a b => by
    rw [hprod a b]
    change (U * (R b * R a) * V) *ᵥ (U *ᵥ w) = U *ᵥ ((R b * R a) *ᵥ w)
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (U * (R b * R a)) V U,
      hVU, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j
    have heq : (fun p : Fin 3 × Fin 3 => (R' p.2 * R' p.1) i j) =
        ∑ k : Fin 4, ∑ l : Fin 4, (U i k * V l j) • (fun p : Fin 3 × Fin 3 => (R p.2 * R p.1) k l) := by
      ext ⟨a, b⟩
      rw [hprod a b]
      simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [heq]
    refine Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ => ?_
    by_cases hk : k = 0
    · subst hk
      have h0i : (0 : Fin 4) < i := Nat.pos_of_ne_zero (fun e => hi (Fin.ext e))
      rw [hU_up i 0 h0i, zero_mul, zero_smul]; exact (opKerQ h).zero_mem
    · exact (opKerQ h).smul_mem _ (hM_mem k hk l)
  · intro i
    have heq : (fun p : Fin 3 × Fin 3 => ((R' p.2 * R' p.1) *ᵥ w') i) =
        ∑ k : Fin 4, U i k • (fun p : Fin 3 × Fin 3 => ((R p.2 * R p.1) *ᵥ w) k) := by
      ext ⟨a, b⟩
      rw [hprod_w a b]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq]
    exact Submodule.sum_mem _ fun k _ => (opKerQ h).smul_mem _ (hK_mem k)
  · rw [Fintype.linearIndependent_iff]; intro g hg
    have hsum : ∑ k : Fin 4, (Uᵀ *ᵥ g) k • (fun p : Fin 3 × Fin 3 => ((R p.2 * R p.1) *ᵥ w) k) = 0 := by
      ext ⟨a, b⟩
      have h1 := congr_fun hg (a, b)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hprod_w a b] at h1 ⊢
      let v : Fin 4 → ℂ := (R b * R a) *ᵥ w
      change ∑ k : Fin 4, (Uᵀ *ᵥ g) k * v k = 0
      have h1' : ∑ i : Fin 4, g i * (U *ᵥ v) i = 0 := h1
      rw [← h1']
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    have hUtg : Uᵀ *ᵥ g = 0 := funext (Fintype.linearIndependent_iff.mp hK_li (Uᵀ *ᵥ g) hsum)
    have hg0 : g = 0 := by
      have h1 := congr_arg (Vᵀ *ᵥ ·) hUtg
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hUV, Matrix.transpose_one,
        Matrix.one_mulVec] at h1
      exact h1
    intro i; exact congr_fun hg0 i
  · intro c hc
    have hUt_kill : ∀ a : Fin 3, ∀ m : Fin 4, ∑ k : Fin 4, (Uᵀ *ᵥ c) k * R a k m = 0 := fun a m => by
      have h0 : ∑ j : Fin 4, (∑ i : Fin 4, c i * R' a i j) * U j m = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hc a j, zero_mul]
      have hlhs : ∑ j : Fin 4, (∑ i : Fin 4, c i * R' a i j) * U j m =
          ∑ k : Fin 4, (Uᵀ *ᵥ c) k * R a k m := by
        have hstep : ∀ i : Fin 4, ∑ j : Fin 4, R' a i j * U j m = (U * R a) i m := fun i => by
          rw [← Matrix.mul_apply]
          have hRU : R' a * U = U * R a := by
            change U * R a * V * U = U * R a
            rw [Matrix.mul_assoc (U * R a) V U, hVU, Matrix.mul_one]
          rw [hRU]
        calc ∑ j : Fin 4, (∑ i : Fin 4, c i * R' a i j) * U j m
            = ∑ i : Fin 4, c i * (∑ j : Fin 4, R' a i j * U j m) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ i : Fin 4, c i * (U * R a) i m := Finset.sum_congr rfl fun i _ => by rw [hstep i]
          _ = ∑ k : Fin 4, (Uᵀ *ᵥ c) k * R a k m := by
                simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
                simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
      rw [← hlhs]; exact h0
    have hUtc := him_rk (Uᵀ *ᵥ c) hUt_kill
    have hc0 := congr_arg (Vᵀ *ᵥ ·) hUtc
    rwa [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hUV, Matrix.transpose_one,
      Matrix.one_mulVec] at hc0
  · intro a
    refine ⟨?_, ?_, ?_⟩
    · simp only [R', Matrix.mul_apply, Fin.sum_univ_four,
        hU_up 2 0 (by decide), hU_up 2 1 (by decide),
        hV_up 1 0 (by decide), hV_up 2 0 (by decide), hV_up 3 0 (by decide),
        (hhess a).1, (hhess a).2.1]; ring
    · simp only [R', Matrix.mul_apply, Fin.sum_univ_four,
        hU_up 3 0 (by decide), hU_up 3 1 (by decide), hU_up 3 2 (by decide),
        hV_up 1 0 (by decide), hV_up 2 0 (by decide), hV_up 3 0 (by decide),
        (hhess a).2.1]; ring
    · simp only [R', Matrix.mul_apply, Fin.sum_univ_four,
        hU_up 3 0 (by decide), hU_up 3 1 (by decide), hU_up 3 2 (by decide),
        hV_up 2 1 (by decide), hV_up 3 1 (by decide),
        (hhess a).2.1, (hhess a).2.2]; ring
  · intro a
    refine ⟨?_, ?_, ?_⟩
    · simp only [R', Matrix.mul_apply, Fin.sum_univ_four,
        hU_up 1 0 (by decide), hV_up 1 0 (by decide), hV_up 2 0 (by decide), hV_up 3 0 (by decide),
        (hhess a).1, (hhess a).2.1]; ring
    · simp only [R', Matrix.mul_apply, Fin.sum_univ_four,
        hU_up 2 0 (by decide), hU_up 2 1 (by decide), hV_up 2 1 (by decide), hV_up 3 1 (by decide),
        (hhess a).1, (hhess a).2.1, (hhess a).2.2]; ring
    · simp only [R', Matrix.mul_apply, Fin.sum_univ_four,
        hU_up 3 0 (by decide), hU_up 3 1 (by decide), hU_up 3 2 (by decide), hV_up 3 2 (by decide),
        (hhess a).2.1, (hhess a).2.2]; ring

/-- Elementary unit-upper-triangular shear `I + c E_{p,q}` (`p < q`). -/
private def elemU (p q : Fin 4) (c : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => (if i = j then 1 else 0) + (if i = p ∧ j = q then c else 0)

private lemma elemU_mul_neg (p q : Fin 4) (hpq : p < q) (c : ℂ) :
    elemU p q c * elemU p q (-c) = 1 := by
  have hne : p ≠ q := ne_of_lt hpq
  ext i j
  simp only [elemU, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_four]
  fin_cases p <;> fin_cases q <;> first | exact absurd hpq (by decide) | (fin_cases i <;> fin_cases j <;> simp)

private lemma elemU_up (p q : Fin 4) (hpq : p < q) (c : ℂ) (i j : Fin 4) (hji : j < i) :
    elemU p q c i j = 0 := by
  have h1 : i ≠ j := ne_of_gt hji
  have h2 : ¬ (i = p ∧ j = q) := fun ⟨hi, hj⟩ => by subst hi; subst hj; exact absurd (lt_trans hpq hji) (lt_irrefl _)
  simp [elemU, h1, h2]

private lemma elemU_diag (p q : Fin 4) (hpq : p < q) (c : ℂ) (i : Fin 4) :
    elemU p q c i i = 1 := by
  have h2 : ¬ (i = p ∧ i = q) := fun ⟨hi, hj⟩ => ne_of_lt hpq (hi.symm.trans hj)
  simp [elemU, h2]

private lemma elemU_conj_entry (p q : Fin 4) (c : ℂ) (A : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    (elemU p q c * A * elemU p q (-c)) i j =
      A i j + (if i = p then c * A q j else 0)
        - (if j = q then c * A i p else 0)
        - (if i = p ∧ j = q then c * c * A q p else 0) := by
  have hL : ∀ k : Fin 4, (elemU p q c * A) i k = A i k + (if i = p then c * A q k else 0) := fun k => by
    simp only [elemU, Matrix.mul_apply, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
    have h1 : ∑ l : Fin 4, (if i = l then (1 : ℂ) else 0) * A l k = A i k := by
      rw [Finset.sum_eq_single i]; · simp
      · intro l _ hl; simp [hl.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have h2 : ∑ l : Fin 4, (if i = p ∧ l = q then c else 0) * A l k = if i = p then c * A q k else 0 := by
      rw [Finset.sum_eq_single q]; · by_cases hip : i = p <;> simp [hip]
      · intro l _ hl; simp [hl]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [h1, h2]
  rw [Matrix.mul_apply]; simp_rw [hL]
  simp only [elemU, Matrix.of_apply, mul_add, Finset.sum_add_distrib]
  have h3 : ∑ k : Fin 4, (A i k + if i = p then c * A q k else 0) * (if k = j then 1 else 0) =
      A i j + if i = p then c * A q j else 0 := by
    rw [Finset.sum_eq_single j]; · simp
    · intro k _ hk; simp [hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h4 : ∑ k : Fin 4, (A i k + if i = p then c * A q k else 0) * (if k = p ∧ j = q then -c else 0) =
      (if j = q then -(c * A i p) else 0) + (if i = p ∧ j = q then -(c * c * A q p) else 0) := by
    rw [Finset.sum_eq_single p]
    · by_cases hip : i = p <;> by_cases hjq : j = q <;> simp [hip, hjq] <;> ring
    · intro k _ hk; simp [hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [h3, h4]; by_cases hip : i = p <;> by_cases hjq : j = q <;> simp [hip, hjq] <;> ring

/-- **6-Step Gauge Reduction for NF1** (`(2,3), (1,2), (0,1), (1,3), (0,2), (0,3)`) → `hessenberg_nf1_ff`! -/
private lemma hessenberg_nf1_ungauged_ff (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 4)
    (hdim3 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3))
    (h6 : IsFF1DOpenQ h 6)
    (R : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) (w : Fin 4 → ℂ)
    (hM_mem : ∀ (i : Fin 4), i ≠ 0 → ∀ (j : Fin 4), (fun p : Fin 3 × Fin 3 => (R p.2 * R p.1) i j) ∈ opKerQ h)
    (hK_mem : ∀ i : Fin 4, (fun p : Fin 3 × Fin 3 => ((R p.2 * R p.1) *ᵥ w) i) ∈ opKerQ h)
    (hK_li : LinearIndependent ℂ (fun i : Fin 4 => (fun p : Fin 3 × Fin 3 => ((R p.2 * R p.1) *ᵥ w) i)))
    (him_rk : ∀ c : Fin 4 → ℂ, (∀ a : Fin 3, ∀ j : Fin 4, ∑ i : Fin 4, c i * R a i j = 0) → c = 0)
    (hhess : ∀ a : Fin 3, R a 2 0 = 0 ∧ R a 3 0 = 0 ∧ R a 3 1 = 0)
    (hal : R 0 1 0 = 1 ∧ R 1 1 0 = 0 ∧ R 2 1 0 = 0)
    (hbe : R 0 2 1 = 0 ∧ R 1 2 1 = 1 ∧ R 2 2 1 = 0)
    (hga : R 0 3 2 = 0 ∧ R 1 3 2 = 0 ∧ R 2 3 2 = 1) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  -- Step 1: `(2, 3)` zeros `R 2 3 3`
  let c1 := R 2 3 3
  obtain ⟨hM1, hK1, hli1, him1, hh1, hs1⟩ :=
    hessenberg_upper_conj h R w hM_mem hK_mem hK_li him_rk hhess (elemU 2 3 c1) (elemU 2 3 (-c1))
      (elemU_mul_neg 2 3 (by decide) c1) (by simpa using elemU_mul_neg 2 3 (by decide) (-c1))
      (elemU_up 2 3 (by decide) c1) (elemU_up 2 3 (by decide) (-c1))
  let R1 := fun a => elemU 2 3 c1 * R a * elemU 2 3 (-c1)
  let w1 := elemU 2 3 c1 *ᵥ w
  have hal1 : R1 0 1 0 = 1 ∧ R1 1 1 0 = 0 ∧ R1 2 1 0 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R1, (hs1 _).1, elemU_diag 2 3 (by decide), hal.1, hal.2.1, hal.2.2]
  have hbe1 : R1 0 2 1 = 0 ∧ R1 1 2 1 = 1 ∧ R1 2 2 1 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R1, (hs1 _).2.1, elemU_diag 2 3 (by decide), hbe.1, hbe.2.1, hbe.2.2]
  have hga1 : R1 0 3 2 = 0 ∧ R1 1 3 2 = 0 ∧ R1 2 3 2 = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R1, (hs1 _).2.2, elemU_diag 2 3 (by decide), hga.1, hga.2.1, hga.2.2]
  have hz1_t2 : R1 2 3 3 = 0 := by simp [R1, elemU_conj_entry, hga.2.2, c1]
  -- Step 2: `(1, 2)` zeros `R 1 2 2`, preserves `R 2 3 3`
  let c2 := R1 1 2 2
  obtain ⟨hM2, hK2, hli2, him2, hh2, hs2⟩ :=
    hessenberg_upper_conj h R1 w1 hM1 hK1 hli1 him1 hh1 (elemU 1 2 c2) (elemU 1 2 (-c2))
      (elemU_mul_neg 1 2 (by decide) c2) (by simpa using elemU_mul_neg 1 2 (by decide) (-c2))
      (elemU_up 1 2 (by decide) c2) (elemU_up 1 2 (by decide) (-c2))
  let R2 := fun a => elemU 1 2 c2 * R1 a * elemU 1 2 (-c2)
  let w2 := elemU 1 2 c2 *ᵥ w1
  have hal2 : R2 0 1 0 = 1 ∧ R2 1 1 0 = 0 ∧ R2 2 1 0 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R2, (hs2 _).1, elemU_diag 1 2 (by decide), hal1.1, hal1.2.1, hal1.2.2]
  have hbe2 : R2 0 2 1 = 0 ∧ R2 1 2 1 = 1 ∧ R2 2 2 1 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R2, (hs2 _).2.1, elemU_diag 1 2 (by decide), hbe1.1, hbe1.2.1, hbe1.2.2]
  have hga2 : R2 0 3 2 = 0 ∧ R2 1 3 2 = 0 ∧ R2 2 3 2 = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R2, (hs2 _).2.2, elemU_diag 1 2 (by decide), hga1.1, hga1.2.1, hga1.2.2]
  have hz2_t2 : R2 2 3 3 = 0 := by simp [R2, elemU_conj_entry, hz1_t2]
  have hz2_g1 : R2 1 2 2 = 0 := by simp [R2, elemU_conj_entry, hbe1.2.1, c2]
  -- Step 3: `(0, 1)` zeros `R 0 1 1`, preserves `R 2 3 3, R 1 2 2`
  let c3 := R2 0 1 1
  obtain ⟨hM3, hK3, hli3, him3, hh3, hs3⟩ :=
    hessenberg_upper_conj h R2 w2 hM2 hK2 hli2 him2 hh2 (elemU 0 1 c3) (elemU 0 1 (-c3))
      (elemU_mul_neg 0 1 (by decide) c3) (by simpa using elemU_mul_neg 0 1 (by decide) (-c3))
      (elemU_up 0 1 (by decide) c3) (elemU_up 0 1 (by decide) (-c3))
  let R3 := fun a => elemU 0 1 c3 * R2 a * elemU 0 1 (-c3)
  let w3 := elemU 0 1 c3 *ᵥ w2
  have hal3 : R3 0 1 0 = 1 ∧ R3 1 1 0 = 0 ∧ R3 2 1 0 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R3, (hs3 _).1, elemU_diag 0 1 (by decide), hal2.1, hal2.2.1, hal2.2.2]
  have hbe3 : R3 0 2 1 = 0 ∧ R3 1 2 1 = 1 ∧ R3 2 2 1 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R3, (hs3 _).2.1, elemU_diag 0 1 (by decide), hbe2.1, hbe2.2.1, hbe2.2.2]
  have hga3 : R3 0 3 2 = 0 ∧ R3 1 3 2 = 0 ∧ R3 2 3 2 = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R3, (hs3 _).2.2, elemU_diag 0 1 (by decide), hga2.1, hga2.2.1, hga2.2.2]
  have hz3_t2 : R3 2 3 3 = 0 := by simp [R3, elemU_conj_entry, hz2_t2]
  have hz3_g1 : R3 1 2 2 = 0 := by simp [R3, elemU_conj_entry, hz2_g1]
  have hz3_d0 : R3 0 1 1 = 0 := by simp [R3, elemU_conj_entry, hal2.1, c3]
  -- Step 4: `(1, 3)` zeros `R 1 2 3`, preserves `R 2 3 3, R 1 2 2, R 0 1 1`
  let c4 := R3 1 2 3
  obtain ⟨hM4, hK4, hli4, him4, hh4, hs4⟩ :=
    hessenberg_upper_conj h R3 w3 hM3 hK3 hli3 him3 hh3 (elemU 1 3 c4) (elemU 1 3 (-c4))
      (elemU_mul_neg 1 3 (by decide) c4) (by simpa using elemU_mul_neg 1 3 (by decide) (-c4))
      (elemU_up 1 3 (by decide) c4) (elemU_up 1 3 (by decide) (-c4))
  let R4 := fun a => elemU 1 3 c4 * R3 a * elemU 1 3 (-c4)
  let w4 := elemU 1 3 c4 *ᵥ w3
  have hal4 : R4 0 1 0 = 1 ∧ R4 1 1 0 = 0 ∧ R4 2 1 0 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R4, (hs4 _).1, elemU_diag 1 3 (by decide), hal3.1, hal3.2.1, hal3.2.2]
  have hbe4 : R4 0 2 1 = 0 ∧ R4 1 2 1 = 1 ∧ R4 2 2 1 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R4, (hs4 _).2.1, elemU_diag 1 3 (by decide), hbe3.1, hbe3.2.1, hbe3.2.2]
  have hga4 : R4 0 3 2 = 0 ∧ R4 1 3 2 = 0 ∧ R4 2 3 2 = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R4, (hs4 _).2.2, elemU_diag 1 3 (by decide), hga3.1, hga3.2.1, hga3.2.2]
  have hz4_t2 : R4 2 3 3 = 0 := by simp [R4, elemU_conj_entry, hz3_t2, show R3 2 3 1 = 0 from (hh3 2).2.2]
  have hz4_g1 : R4 1 2 2 = 0 := by simp [R4, elemU_conj_entry, hz3_g1]
  have hz4_d0 : R4 0 1 1 = 0 := by simp [R4, elemU_conj_entry, hz3_d0, show R3 0 3 1 = 0 from (hh3 0).2.2]
  have hz4_h1 : R4 1 2 3 = 0 := by simp [R4, elemU_conj_entry, hbe3.2.1, c4]
  -- Step 5: `(0, 2)` zeros `R 0 1 2`, preserves all 4 previous zeros
  let c5 := R4 0 1 2
  obtain ⟨hM5, hK5, hli5, him5, hh5, hs5⟩ :=
    hessenberg_upper_conj h R4 w4 hM4 hK4 hli4 him4 hh4 (elemU 0 2 c5) (elemU 0 2 (-c5))
      (elemU_mul_neg 0 2 (by decide) c5) (by simpa using elemU_mul_neg 0 2 (by decide) (-c5))
      (elemU_up 0 2 (by decide) c5) (elemU_up 0 2 (by decide) (-c5))
  let R5 := fun a => elemU 0 2 c5 * R4 a * elemU 0 2 (-c5)
  let w5 := elemU 0 2 c5 *ᵥ w4
  have hal5 : R5 0 1 0 = 1 ∧ R5 1 1 0 = 0 ∧ R5 2 1 0 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R5, (hs5 _).1, elemU_diag 0 2 (by decide), hal4.1, hal4.2.1, hal4.2.2]
  have hbe5 : R5 0 2 1 = 0 ∧ R5 1 2 1 = 1 ∧ R5 2 2 1 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R5, (hs5 _).2.1, elemU_diag 0 2 (by decide), hbe4.1, hbe4.2.1, hbe4.2.2]
  have hga5 : R5 0 3 2 = 0 ∧ R5 1 3 2 = 0 ∧ R5 2 3 2 = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R5, (hs5 _).2.2, elemU_diag 0 2 (by decide), hga4.1, hga4.2.1, hga4.2.2]
  have hz5_t2 : R5 2 3 3 = 0 := by simp [R5, elemU_conj_entry, hz4_t2]
  have hz5_g1 : R5 1 2 2 = 0 := by simp [R5, elemU_conj_entry, hz4_g1, show R4 1 2 0 = 0 from (hh4 1).1]
  have hz5_d0 : R5 0 1 1 = 0 := by simp [R5, elemU_conj_entry, hz4_d0]
  have hz5_h1 : R5 1 2 3 = 0 := by simp [R5, elemU_conj_entry, hz4_h1]
  have hz5_e0 : R5 0 1 2 = 0 := by simp [R5, elemU_conj_entry, hal4.1, c5]
  -- Step 6: `(0, 3)` zeros `R 0 1 3`, preserves all 5 previous zeros
  let c6 := R5 0 1 3
  obtain ⟨hM6, hK6, hli6, him6, hh6, hs6⟩ :=
    hessenberg_upper_conj h R5 w5 hM5 hK5 hli5 him5 hh5 (elemU 0 3 c6) (elemU 0 3 (-c6))
      (elemU_mul_neg 0 3 (by decide) c6) (by simpa using elemU_mul_neg 0 3 (by decide) (-c6))
      (elemU_up 0 3 (by decide) c6) (elemU_up 0 3 (by decide) (-c6))
  let R6 := fun a => elemU 0 3 c6 * R5 a * elemU 0 3 (-c6)
  let w6 := elemU 0 3 c6 *ᵥ w5
  have hal6 : R6 0 1 0 = 1 ∧ R6 1 1 0 = 0 ∧ R6 2 1 0 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R6, (hs6 _).1, elemU_diag 0 3 (by decide), hal5.1, hal5.2.1, hal5.2.2]
  have hbe6 : R6 0 2 1 = 0 ∧ R6 1 2 1 = 1 ∧ R6 2 2 1 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R6, (hs6 _).2.1, elemU_diag 0 3 (by decide), hbe5.1, hbe5.2.1, hbe5.2.2]
  have hga6 : R6 0 3 2 = 0 ∧ R6 1 3 2 = 0 ∧ R6 2 3 2 = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R6, (hs6 _).2.2, elemU_diag 0 3 (by decide), hga5.1, hga5.2.1, hga5.2.2]
  have hgauge6 : R6 0 1 1 = 0 ∧ R6 1 2 2 = 0 ∧ R6 2 3 3 = 0 ∧ R6 0 1 2 = 0 ∧ R6 1 2 3 = 0 ∧ R6 0 1 3 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [R6, elemU_conj_entry, hz5_d0]
    · simp [R6, elemU_conj_entry, hz5_g1]
    · simp [R6, elemU_conj_entry, hz5_t2, show R5 2 3 0 = 0 from (hh5 2).2.1]
    · simp [R6, elemU_conj_entry, hz5_e0]
    · simp [R6, elemU_conj_entry, hz5_h1, show R5 1 2 0 = 0 from (hh5 1).1]
    · simp [R6, elemU_conj_entry, hal5.1, c6]
  exact hessenberg_nf1_ff h hdimK hdim3 h6 R6 w6 hM6 hK6 hli6 him6 hh6 hal6 hbe6 hga6 hgauge6

/-- **6-Step Gauge Reduction for NF2** (`(2,3), (1,2), (0,1), (1,3), (0,2), (0,3)`) → `hessenberg_nf2_ff`! -/
private lemma hessenberg_nf2_ungauged_ff (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 4)
    (hdim3 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3))
    (R : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) (w : Fin 4 → ℂ)
    (hM_mem : ∀ (i : Fin 4), i ≠ 0 → ∀ (j : Fin 4), (fun p : Fin 3 × Fin 3 => (R p.2 * R p.1) i j) ∈ opKerQ h)
    (hK_mem : ∀ i : Fin 4, (fun p : Fin 3 × Fin 3 => ((R p.2 * R p.1) *ᵥ w) i) ∈ opKerQ h)
    (hK_li : LinearIndependent ℂ (fun i : Fin 4 => (fun p : Fin 3 × Fin 3 => ((R p.2 * R p.1) *ᵥ w) i)))
    (him_rk : ∀ c : Fin 4 → ℂ, (∀ a : Fin 3, ∀ j : Fin 4, ∑ i : Fin 4, c i * R a i j = 0) → c = 0)
    (hhess : ∀ a : Fin 3, R a 2 0 = 0 ∧ R a 3 0 = 0 ∧ R a 3 1 = 0)
    (hal : R 0 1 0 = 1 ∧ R 1 1 0 = 0 ∧ R 2 1 0 = 0)
    (hbe : R 0 2 1 = 0 ∧ R 1 2 1 = 1 ∧ R 2 2 1 = 0)
    (hga : R 0 3 2 = 1 ∧ R 1 3 2 = 1 ∧ R 2 3 2 = 0) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  -- Step 1: `(2, 3)` zeros `R 0 3 3`
  let c1 := R 0 3 3
  obtain ⟨hM1, hK1, hli1, him1, hh1, hs1⟩ :=
    hessenberg_upper_conj h R w hM_mem hK_mem hK_li him_rk hhess (elemU 2 3 c1) (elemU 2 3 (-c1))
      (elemU_mul_neg 2 3 (by decide) c1) (by simpa using elemU_mul_neg 2 3 (by decide) (-c1))
      (elemU_up 2 3 (by decide) c1) (elemU_up 2 3 (by decide) (-c1))
  let R1 := fun a => elemU 2 3 c1 * R a * elemU 2 3 (-c1)
  let w1 := elemU 2 3 c1 *ᵥ w
  have hal1 : R1 0 1 0 = 1 ∧ R1 1 1 0 = 0 ∧ R1 2 1 0 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R1, (hs1 _).1, elemU_diag 2 3 (by decide), hal.1, hal.2.1, hal.2.2]
  have hbe1 : R1 0 2 1 = 0 ∧ R1 1 2 1 = 1 ∧ R1 2 2 1 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R1, (hs1 _).2.1, elemU_diag 2 3 (by decide), hbe.1, hbe.2.1, hbe.2.2]
  have hga1 : R1 0 3 2 = 1 ∧ R1 1 3 2 = 1 ∧ R1 2 3 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R1, (hs1 _).2.2, elemU_diag 2 3 (by decide), hga.1, hga.2.1, hga.2.2]
  have hz1_t0 : R1 0 3 3 = 0 := by simp [R1, elemU_conj_entry, hga.1, c1]
  -- Step 2: `(1, 2)` zeros `R 1 2 2`, preserves `R 0 3 3`
  let c2 := R1 1 2 2
  obtain ⟨hM2, hK2, hli2, him2, hh2, hs2⟩ :=
    hessenberg_upper_conj h R1 w1 hM1 hK1 hli1 him1 hh1 (elemU 1 2 c2) (elemU 1 2 (-c2))
      (elemU_mul_neg 1 2 (by decide) c2) (by simpa using elemU_mul_neg 1 2 (by decide) (-c2))
      (elemU_up 1 2 (by decide) c2) (elemU_up 1 2 (by decide) (-c2))
  let R2 := fun a => elemU 1 2 c2 * R1 a * elemU 1 2 (-c2)
  let w2 := elemU 1 2 c2 *ᵥ w1
  have hal2 : R2 0 1 0 = 1 ∧ R2 1 1 0 = 0 ∧ R2 2 1 0 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R2, (hs2 _).1, elemU_diag 1 2 (by decide), hal1.1, hal1.2.1, hal1.2.2]
  have hbe2 : R2 0 2 1 = 0 ∧ R2 1 2 1 = 1 ∧ R2 2 2 1 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R2, (hs2 _).2.1, elemU_diag 1 2 (by decide), hbe1.1, hbe1.2.1, hbe1.2.2]
  have hga2 : R2 0 3 2 = 1 ∧ R2 1 3 2 = 1 ∧ R2 2 3 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R2, (hs2 _).2.2, elemU_diag 1 2 (by decide), hga1.1, hga1.2.1, hga1.2.2]
  have hz2_t0 : R2 0 3 3 = 0 := by simp [R2, elemU_conj_entry, hz1_t0]
  have hz2_g1 : R2 1 2 2 = 0 := by simp [R2, elemU_conj_entry, hbe1.2.1, c2]
  -- Step 3: `(0, 1)` zeros `R 0 1 1`, preserves `R 0 3 3, R 1 2 2`
  let c3 := R2 0 1 1
  obtain ⟨hM3, hK3, hli3, him3, hh3, hs3⟩ :=
    hessenberg_upper_conj h R2 w2 hM2 hK2 hli2 him2 hh2 (elemU 0 1 c3) (elemU 0 1 (-c3))
      (elemU_mul_neg 0 1 (by decide) c3) (by simpa using elemU_mul_neg 0 1 (by decide) (-c3))
      (elemU_up 0 1 (by decide) c3) (elemU_up 0 1 (by decide) (-c3))
  let R3 := fun a => elemU 0 1 c3 * R2 a * elemU 0 1 (-c3)
  let w3 := elemU 0 1 c3 *ᵥ w2
  have hal3 : R3 0 1 0 = 1 ∧ R3 1 1 0 = 0 ∧ R3 2 1 0 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R3, (hs3 _).1, elemU_diag 0 1 (by decide), hal2.1, hal2.2.1, hal2.2.2]
  have hbe3 : R3 0 2 1 = 0 ∧ R3 1 2 1 = 1 ∧ R3 2 2 1 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R3, (hs3 _).2.1, elemU_diag 0 1 (by decide), hbe2.1, hbe2.2.1, hbe2.2.2]
  have hga3 : R3 0 3 2 = 1 ∧ R3 1 3 2 = 1 ∧ R3 2 3 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R3, (hs3 _).2.2, elemU_diag 0 1 (by decide), hga2.1, hga2.2.1, hga2.2.2]
  have hz3_t0 : R3 0 3 3 = 0 := by simp [R3, elemU_conj_entry, hz2_t0]
  have hz3_g1 : R3 1 2 2 = 0 := by simp [R3, elemU_conj_entry, hz2_g1]
  have hz3_d0 : R3 0 1 1 = 0 := by simp [R3, elemU_conj_entry, hal2.1, c3]
  -- Step 4: `(1, 3)` zeros `R 1 2 3`, preserves `R 0 3 3, R 1 2 2, R 0 1 1`
  let c4 := R3 1 2 3
  obtain ⟨hM4, hK4, hli4, him4, hh4, hs4⟩ :=
    hessenberg_upper_conj h R3 w3 hM3 hK3 hli3 him3 hh3 (elemU 1 3 c4) (elemU 1 3 (-c4))
      (elemU_mul_neg 1 3 (by decide) c4) (by simpa using elemU_mul_neg 1 3 (by decide) (-c4))
      (elemU_up 1 3 (by decide) c4) (elemU_up 1 3 (by decide) (-c4))
  let R4 := fun a => elemU 1 3 c4 * R3 a * elemU 1 3 (-c4)
  let w4 := elemU 1 3 c4 *ᵥ w3
  have hal4 : R4 0 1 0 = 1 ∧ R4 1 1 0 = 0 ∧ R4 2 1 0 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R4, (hs4 _).1, elemU_diag 1 3 (by decide), hal3.1, hal3.2.1, hal3.2.2]
  have hbe4 : R4 0 2 1 = 0 ∧ R4 1 2 1 = 1 ∧ R4 2 2 1 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R4, (hs4 _).2.1, elemU_diag 1 3 (by decide), hbe3.1, hbe3.2.1, hbe3.2.2]
  have hga4 : R4 0 3 2 = 1 ∧ R4 1 3 2 = 1 ∧ R4 2 3 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R4, (hs4 _).2.2, elemU_diag 1 3 (by decide), hga3.1, hga3.2.1, hga3.2.2]
  have hz4_t0 : R4 0 3 3 = 0 := by simp [R4, elemU_conj_entry, hz3_t0, show R3 0 3 1 = 0 from (hh3 0).2.2]
  have hz4_g1 : R4 1 2 2 = 0 := by simp [R4, elemU_conj_entry, hz3_g1]
  have hz4_d0 : R4 0 1 1 = 0 := by simp [R4, elemU_conj_entry, hz3_d0, show R3 0 3 1 = 0 from (hh3 0).2.2]
  have hz4_h1 : R4 1 2 3 = 0 := by simp [R4, elemU_conj_entry, hbe3.2.1, c4]
  -- Step 5: `(0, 2)` zeros `R 0 1 2`, preserves all 4 previous zeros
  let c5 := R4 0 1 2
  obtain ⟨hM5, hK5, hli5, him5, hh5, hs5⟩ :=
    hessenberg_upper_conj h R4 w4 hM4 hK4 hli4 him4 hh4 (elemU 0 2 c5) (elemU 0 2 (-c5))
      (elemU_mul_neg 0 2 (by decide) c5) (by simpa using elemU_mul_neg 0 2 (by decide) (-c5))
      (elemU_up 0 2 (by decide) c5) (elemU_up 0 2 (by decide) (-c5))
  let R5 := fun a => elemU 0 2 c5 * R4 a * elemU 0 2 (-c5)
  let w5 := elemU 0 2 c5 *ᵥ w4
  have hal5 : R5 0 1 0 = 1 ∧ R5 1 1 0 = 0 ∧ R5 2 1 0 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R5, (hs5 _).1, elemU_diag 0 2 (by decide), hal4.1, hal4.2.1, hal4.2.2]
  have hbe5 : R5 0 2 1 = 0 ∧ R5 1 2 1 = 1 ∧ R5 2 2 1 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R5, (hs5 _).2.1, elemU_diag 0 2 (by decide), hbe4.1, hbe4.2.1, hbe4.2.2]
  have hga5 : R5 0 3 2 = 1 ∧ R5 1 3 2 = 1 ∧ R5 2 3 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R5, (hs5 _).2.2, elemU_diag 0 2 (by decide), hga4.1, hga4.2.1, hga4.2.2]
  have hz5_t0 : R5 0 3 3 = 0 := by simp [R5, elemU_conj_entry, hz4_t0]
  have hz5_g1 : R5 1 2 2 = 0 := by simp [R5, elemU_conj_entry, hz4_g1, show R4 1 2 0 = 0 from (hh4 1).1]
  have hz5_d0 : R5 0 1 1 = 0 := by simp [R5, elemU_conj_entry, hz4_d0]
  have hz5_h1 : R5 1 2 3 = 0 := by simp [R5, elemU_conj_entry, hz4_h1]
  have hz5_e0 : R5 0 1 2 = 0 := by simp [R5, elemU_conj_entry, hal4.1, c5]
  -- Step 6: `(0, 3)` zeros `R 0 1 3`, preserves all 5 previous zeros
  let c6 := R5 0 1 3
  obtain ⟨hM6, hK6, hli6, him6, hh6, hs6⟩ :=
    hessenberg_upper_conj h R5 w5 hM5 hK5 hli5 him5 hh5 (elemU 0 3 c6) (elemU 0 3 (-c6))
      (elemU_mul_neg 0 3 (by decide) c6) (by simpa using elemU_mul_neg 0 3 (by decide) (-c6))
      (elemU_up 0 3 (by decide) c6) (elemU_up 0 3 (by decide) (-c6))
  let R6 := fun a => elemU 0 3 c6 * R5 a * elemU 0 3 (-c6)
  let w6 := elemU 0 3 c6 *ᵥ w5
  have hal6 : R6 0 1 0 = 1 ∧ R6 1 1 0 = 0 ∧ R6 2 1 0 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R6, (hs6 _).1, elemU_diag 0 3 (by decide), hal5.1, hal5.2.1, hal5.2.2]
  have hbe6 : R6 0 2 1 = 0 ∧ R6 1 2 1 = 1 ∧ R6 2 2 1 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R6, (hs6 _).2.1, elemU_diag 0 3 (by decide), hbe5.1, hbe5.2.1, hbe5.2.2]
  have hga6 : R6 0 3 2 = 1 ∧ R6 1 3 2 = 1 ∧ R6 2 3 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [R6, (hs6 _).2.2, elemU_diag 0 3 (by decide), hga5.1, hga5.2.1, hga5.2.2]
  have hgauge6 : R6 0 1 1 = 0 ∧ R6 1 2 2 = 0 ∧ R6 0 3 3 = 0 ∧ R6 0 1 2 = 0 ∧ R6 1 2 3 = 0 ∧ R6 0 1 3 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [R6, elemU_conj_entry, hz5_d0]
    · simp [R6, elemU_conj_entry, hz5_g1]
    · simp [R6, elemU_conj_entry, hz5_t0, show R5 0 3 0 = 0 from (hh5 0).2.1]
    · simp [R6, elemU_conj_entry, hz5_e0]
    · simp [R6, elemU_conj_entry, hz5_h1, show R5 1 2 0 = 0 from (hh5 1).1]
    · simp [R6, elemU_conj_entry, hal5.1, c6]
  exact hessenberg_nf2_ff h hdimK hdim3 R6 w6 hM6 hK6 hli6 him6 hh6 hal6 hbe6 hga6 hgauge6

/-- Physical `GL₃(ℂ)` change `R' a := ∑ k, E a k • R k` on `h' := localBasisOp3 h E⁻¹`! -/
private lemma hessenberg_phys_change (h : TwoQuditOp 3)
    (E : Matrix (Fin 3) (Fin 3) ℂ) (hE : IsUnit E.det)
    (R : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) (w : Fin 4 → ℂ)
    (hM_mem : ∀ (i : Fin 4), i ≠ 0 → ∀ (j : Fin 4), (fun p : Fin 3 × Fin 3 => (R p.2 * R p.1) i j) ∈ opKerQ h)
    (hK_mem : ∀ i : Fin 4, (fun p : Fin 3 × Fin 3 => ((R p.2 * R p.1) *ᵥ w) i) ∈ opKerQ h)
    (hK_li : LinearIndependent ℂ (fun i : Fin 4 => (fun p : Fin 3 × Fin 3 => ((R p.2 * R p.1) *ᵥ w) i)))
    (him_rk : ∀ c : Fin 4 → ℂ, (∀ a : Fin 3, ∀ j : Fin 4, ∑ i : Fin 4, c i * R a i j = 0) → c = 0)
    (hhess : ∀ a : Fin 3, R a 2 0 = 0 ∧ R a 3 0 = 0 ∧ R a 3 1 = 0) :
    let h' := localBasisOp3 h E⁻¹
    let R' : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ := fun a => ∑ k : Fin 3, E a k • R k
    (∀ (i : Fin 4), i ≠ 0 → ∀ (j : Fin 4), (fun p : Fin 3 × Fin 3 => (R' p.2 * R' p.1) i j) ∈ opKerQ h') ∧
    (∀ i : Fin 4, (fun p : Fin 3 × Fin 3 => ((R' p.2 * R' p.1) *ᵥ w) i) ∈ opKerQ h') ∧
    LinearIndependent ℂ (fun i : Fin 4 => (fun p : Fin 3 × Fin 3 => ((R' p.2 * R' p.1) *ᵥ w) i)) ∧
    (∀ c : Fin 4 → ℂ, (∀ a : Fin 3, ∀ j : Fin 4, ∑ i : Fin 4, c i * R' a i j = 0) → c = 0) ∧
    (∀ a : Fin 3, R' a 2 0 = 0 ∧ R' a 3 0 = 0 ∧ R' a 3 1 = 0) ∧
    (∀ a : Fin 3, R' a 1 0 = (E *ᵥ fun k => R k 1 0) a ∧
                  R' a 2 1 = (E *ᵥ fun k => R k 2 1) a ∧
                  R' a 3 2 = (E *ᵥ fun k => R k 3 2) a) := by
  intro h' R'
  have hEinv : IsUnit E⁻¹.det := by
    have h1 : E⁻¹.det * E.det = 1 := by rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ hE, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h1)
  have hM_eq : ∀ i j : Fin 4,
      (fun p : Fin 3 × Fin 3 => (R' p.2 * R' p.1) i j) =
        localBasisE2 E *ᵥ (fun p : Fin 3 × Fin 3 => (R p.2 * R p.1) i j) := fun i j => by
    ext ⟨a, b⟩
    simp only [R', Finset.sum_mul, Finset.mul_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mulVec, dotProduct, localBasisE2, Matrix.of_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hKw_eq : ∀ i : Fin 4,
      (fun p : Fin 3 × Fin 3 => ((R' p.2 * R' p.1) *ᵥ w) i) =
        localBasisE2 E *ᵥ (fun p : Fin 3 × Fin 3 => ((R p.2 * R p.1) *ᵥ w) i) := fun i => by
    ext ⟨a, b⟩
    simp only [Matrix.mulVec, dotProduct, localBasisE2, Matrix.of_apply, Fintype.sum_prod_type]
    have h1 : ∀ j : Fin 4, (R' b * R' a) i j =
        ∑ k : Fin 3, ∑ l : Fin 3, E a k * E b l * (R l * R k) i j := fun j => by
      simpa [Matrix.mulVec, dotProduct, localBasisE2, Matrix.of_apply, Fintype.sum_prod_type] using
        congr_fun (hM_eq i j) (a, b)
    simp_rw [h1, Finset.sum_mul, Finset.mul_sum]
    simp only [Fin.sum_univ_three, Fin.sum_univ_four]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j
    rw [hM_eq i j, mem_opKerQ_localBasisOp3_iff, Matrix.mulVec_mulVec, localBasisE2_inv_mul E hE, Matrix.one_mulVec]
    exact hM_mem i hi j
  · intro i
    rw [hKw_eq i, mem_opKerQ_localBasisOp3_iff, Matrix.mulVec_mulVec, localBasisE2_inv_mul E hE, Matrix.one_mulVec]
    exact hK_mem i
  · rw [Fintype.linearIndependent_iff]; intro g hg
    have h1 : ∑ i : Fin 4, g i • (fun p : Fin 3 × Fin 3 => ((R p.2 * R p.1) *ᵥ w) i) = 0 := by
      have hmul := congr_arg (localBasisE2 E⁻¹ *ᵥ ·) hg
      rw [Matrix.mulVec_zero] at hmul
      have hlin : localBasisE2 E⁻¹ *ᵥ ∑ i : Fin 4, g i • (fun p : Fin 3 × Fin 3 => ((R' p.2 * R' p.1) *ᵥ w) i) =
          ∑ i : Fin 4, g i • (fun p : Fin 3 × Fin 3 => ((R p.2 * R p.1) *ᵥ w) i) := by
        let f : TwoQudit 3 →ₗ[ℂ] TwoQudit 3 := (localBasisE2 E⁻¹).mulVecLin
        have hf : ∀ v : TwoQudit 3, f v = localBasisE2 E⁻¹ *ᵥ v := fun _ => rfl
        rw [← hf, map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, hf, hKw_eq i, Matrix.mulVec_mulVec, localBasisE2_inv_mul E hE, Matrix.one_mulVec]
      rwa [hlin] at hmul
    exact Fintype.linearIndependent_iff.mp hK_li g h1
  · intro c hc
    refine him_rk c fun k j => ?_
    have h0 : ∑ a : Fin 3, E⁻¹ k a * (∑ i : Fin 4, c i * R' a i j) = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [hc a j, mul_zero]
    have hlhs : ∑ a : Fin 3, E⁻¹ k a * (∑ i : Fin 4, c i * R' a i j) = ∑ i : Fin 4, c i * R k i j := by
      have hrec : ∀ i : Fin 4, ∑ a : Fin 3, E⁻¹ k a * R' a i j = R k i j := fun i => by
        simp only [R', Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hstep : ∀ l : Fin 3, ∑ a : Fin 3, E⁻¹ k a * (E a l * R l i j) = (E⁻¹ * E) k l * R l i j := fun l => by
          rw [Matrix.mul_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
        simp_rw [hstep, Matrix.nonsing_inv_mul _ hE, Matrix.one_apply]
        rw [Finset.sum_eq_single k]; · simp
        · intro l _ hl; simp [hl.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      calc ∑ a : Fin 3, E⁻¹ k a * (∑ i : Fin 4, c i * R' a i j)
          = ∑ i : Fin 4, c i * (∑ a : Fin 3, E⁻¹ k a * R' a i j) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ i : Fin 4, c i * R k i j := Finset.sum_congr rfl fun i _ => by rw [hrec i]
    rwa [← hlhs]
  · intro a; refine ⟨?_, ?_, ?_⟩ <;>
      simp [R', Matrix.smul_apply, (hhess 0).1, (hhess 0).2.1, (hhess 0).2.2,
        (hhess 1).1, (hhess 1).2.1, (hhess 1).2.2, (hhess 2).1, (hhess 2).2.1, (hhess 2).2.2, Fin.sum_univ_three]
  · intro a; refine ⟨?_, ?_, ?_⟩ <;>
      simp [R', Matrix.sum_apply, Matrix.smul_apply, Matrix.mulVec, dotProduct]

/-- **Branch 4B Closure (`dim K = 4, g_3 = 4, L_z : A_2 ≃ A_3` bijective, `IsFF1DOpenQ h 6`)**:
    Closes ALL bijective-`L_z` cases at `(dim K = 4, g_3 = 4)` unconditionally over `ℂ`! -/
theorem qutrit_dimK_four_g3_four_bijective_ff (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 4)
    (hdim3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 4)
    (h6 : IsFF1DOpenQ h 6)
    (z : Qudit 3) (hbij : Function.Bijective (algMulL (rowSpaceQ h) 2 z)) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  classical
  let R := rowSpaceQ h
  let eL : QuadAlg R 2 ≃ₗ[ℂ] QuadAlg R 3 := LinearEquiv.ofBijective (algMulL R 2 z) hbij
  have heL : ∀ u : QuadAlg R 2, eL u = algMulL R 2 z u := fun _ => rfl
  let ρ (a : Fin 3) : QuadAlg R 2 →ₗ[ℂ] QuadAlg R 2 :=
    eL.symm.toLinearMap.comp (algMulR R 2 (Pi.single a 1))
  have hdimA2 : Module.finrank ℂ (QuadAlg R 2) = 4 := by
    rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg, finrank_groundSpace1DOpenQ_two_eq_opKerQ, hdimK]
  have hdimA6_pos : 0 < Module.finrank ℂ (QuadAlg R 6) := by
    rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]
    exact (isFF1DOpenQ_iff_finrank_pos h 6).mp h6
  -- Surjectivity propagates to ALL degrees `≥ 2`!
  have hsurj2 : Function.Surjective (algMulL R 2 z) := hbij.2
  have hsurj3 : Function.Surjective (algMulL R 3 z) := algMulL_surjective_succ (by decide) R z hsurj2
  have hsurj4 : Function.Surjective (algMulL R 4 z) := algMulL_surjective_succ (by decide) R z hsurj3
  have hsurj5 : Function.Surjective (algMulL R 5 z) := algMulL_surjective_succ (by decide) R z hsurj4
  -- Iterated left-multiplication maps `f1, f2, f3, f4` from `A_2`!
  let f1 : QuadAlg R 2 →ₗ[ℂ] QuadAlg R 3 := algMulL R 2 z
  let f2 : QuadAlg R 2 →ₗ[ℂ] QuadAlg R 4 := (algMulL R 3 z).comp f1
  let f3 : QuadAlg R 2 →ₗ[ℂ] QuadAlg R 5 := (algMulL R 4 z).comp f2
  let f4 : QuadAlg R 2 →ₗ[ℂ] QuadAlg R 6 := (algMulL R 5 z).comp f3
  have hf4_surj : Function.Surjective f4 := hsurj5.comp (hsurj4.comp (hsurj3.comp hsurj2))
  let K2 : Submodule ℂ (QuadAlg R 2) := LinearMap.ker f2
  let K3 : Submodule ℂ (QuadAlg R 2) := LinearMap.ker f3
  let K4 : Submodule ℂ (QuadAlg R 2) := LinearMap.ker f4
  have hK23 : K2 ≤ K3 := fun u hu => by
    rw [LinearMap.mem_ker] at hu ⊢; change algMulL R 4 z (f2 u) = 0; rw [hu, map_zero]
  have hK34 : K3 ≤ K4 := fun u hu => by
    rw [LinearMap.mem_ker] at hu ⊢; change algMulL R 5 z (f3 u) = 0; rw [hu, map_zero]
  have hK4_ne_top : K4 ≠ ⊤ := fun htop => by
    have hrn := LinearMap.finrank_range_add_finrank_ker f4
    rw [LinearMap.range_eq_top.mpr hf4_surj, finrank_top] at hrn
    change Module.finrank ℂ (QuadAlg R 6) + Module.finrank ℂ K4 = Module.finrank ℂ (QuadAlg R 2) at hrn
    rw [htop, finrank_top] at hrn; omega
  have hK2_ne_top : K2 ≠ ⊤ := fun htop => hK4_ne_top (top_le_iff.mp (htop ▸ hK23.trans hK34))
  have hK3_ne_top : K3 ≠ ⊤ := fun htop => hK4_ne_top (top_le_iff.mp (htop ▸ hK34))
  -- Fundamental commutation: `f_m (ρ a u) = algMulR R (m + 1) e_a (f_{m - 1} u)`!
  have hf1_ρ : ∀ a u, f1 (ρ a u) = algMulR R 2 (Pi.single a 1) u := fun a u => eL.apply_symm_apply _
  have hf2_ρ : ∀ a u, f2 (ρ a u) = algMulR R 3 (Pi.single a 1) (f1 u) := fun a u => by
    change algMulL R 3 z (f1 (ρ a u)) = _; rw [hf1_ρ a u]; exact algMul_assoc_all R z (Pi.single a 1) u
  have hf3_ρ : ∀ a u, f3 (ρ a u) = algMulR R 4 (Pi.single a 1) (f2 u) := fun a u => by
    change algMulL R 4 z (f2 (ρ a u)) = _; rw [hf2_ρ a u]; exact algMul_assoc_all R z (Pi.single a 1) (f1 u)
  have hf4_ρ : ∀ a u, f4 (ρ a u) = algMulR R 5 (Pi.single a 1) (f3 u) := fun a u => by
    change algMulL R 5 z (f3 (ρ a u)) = _; rw [hf3_ρ a u]; exact algMul_assoc_all R z (Pi.single a 1) (f2 u)
  have hρ_K2 : ∀ a : Fin 3, ∀ u ∈ K2, ρ a u ∈ K3 := fun a u hu => by
    rw [LinearMap.mem_ker] at hu ⊢; rw [hf3_ρ a u, hu, map_zero]
  have hρ_K3 : ∀ a : Fin 3, ∀ u ∈ K3, ρ a u ∈ K4 := fun a u hu => by
    rw [LinearMap.mem_ker] at hu ⊢; rw [hf4_ρ a u, hu, map_zero]
  -- Instant closure via `quotient_invariant_ti_mps` whenever ANY step of `⊥ ≤ K2 ≤ K3 ≤ K4 < ⊤` collapses!
  by_cases hK2_bot : K2 = ⊥
  · exact quotient_invariant_ti_mps h z eL heL ⊥ (by intro h; rw [← hK2_bot] at h; exact hK2_ne_top h)
      (fun a u hu => by rw [Submodule.mem_bot] at hu ⊢; simp [hu]) (hK2_bot.le)
  by_cases hK2_eq3 : K2 = K3
  · exact quotient_invariant_ti_mps h z eL heL K2 hK2_ne_top (fun a u hu => hK2_eq3 ▸ hρ_K2 a u hu) le_rfl
  by_cases hK3_eq4 : K3 = K4
  · exact quotient_invariant_ti_mps h z eL heL K3 hK3_ne_top (fun a u hu => hK3_eq4 ▸ hρ_K3 a u hu) hK23
  -- Otherwise `0 < dim K2 < dim K3 < dim K4 < 4`, so `dim K2 = 1, dim K3 = 2, dim K4 = 3`!
  have hdimK2_pos : 0 < Module.finrank ℂ K2 := by
    by_contra h0; push Not at h0
    exact hK2_bot (Submodule.finrank_eq_zero.mp (by omega))
  have hdimK2_lt3 : Module.finrank ℂ K2 < Module.finrank ℂ K3 :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hK23 hK2_eq3)
  have hdimK3_lt4 : Module.finrank ℂ K3 < Module.finrank ℂ K4 :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hK34 hK3_eq4)
  have hdimK4_lt : Module.finrank ℂ K4 < 4 := by
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hK4_ne_top)
    rw [finrank_top, hdimA2] at hlt; exact hlt
  have hdimK2 : Module.finrank ℂ K2 = 1 := by omega
  have hdimK3 : Module.finrank ℂ K3 = 2 := by omega
  have hdimK4 : Module.finrank ℂ K4 = 3 := by omega
  -- If `K2`, `K3`, or `K4` is `ρ`-invariant, instant closure!
  by_cases hK2_inv : ∀ a : Fin 3, ∀ u ∈ K2, ρ a u ∈ K2
  · exact quotient_invariant_ti_mps h z eL heL K2 hK2_ne_top hK2_inv le_rfl
  by_cases hK3_inv : ∀ a : Fin 3, ∀ u ∈ K3, ρ a u ∈ K3
  · exact quotient_invariant_ti_mps h z eL heL K3 hK3_ne_top hK3_inv hK23
  by_cases hK4_inv : ∀ a : Fin 3, ∀ u ∈ K4, ρ a u ∈ K4
  · exact quotient_invariant_ti_mps h z eL heL K4 hK4_ne_top hK4_inv (hK23.trans hK34)
  -- Pick flag basis `v0 ∈ K2 \ {0}`, `v1 ∈ K3 \ K2`, `v2 ∈ K4 \ K3`, `v3 ∉ K4`!
  obtain ⟨v0, hv0_K2, hv0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK2_bot
  have hex_v1 : ∃ v1 ∈ K3, v1 ∉ K2 := by
    by_contra hall; push Not at hall; exact hK2_eq3 (le_antisymm hK23 fun u hu => hall u hu)
  have hex_v2 : ∃ v2 ∈ K4, v2 ∉ K3 := by
    by_contra hall; push Not at hall; exact hK3_eq4 (le_antisymm hK34 fun u hu => hall u hu)
  have hex_v3 : ∃ v3 : QuadAlg R 2, v3 ∉ K4 := by
    by_contra hall; push Not at hall; exact hK4_ne_top (eq_top_iff.mpr fun u _ => hall u)
  rcases hex_v1 with ⟨v1, hv1_K3, hv1_nK2⟩
  rcases hex_v2 with ⟨v2, hv2_K4, hv2_nK3⟩
  rcases hex_v3 with ⟨v3, hv3_nK4⟩
  let vvec : Fin 4 → QuadAlg R 2 := ![v0, v1, v2, v3]
  have hv_li : LinearIndependent ℂ vvec := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_four] at hg
    simp only [vvec, vec4_0, vec4_1, vec4_2, vec4_3] at hg
    have hg3 : g 3 = 0 := by
      by_contra h3
      have hmem : g 3 • v3 ∈ K4 := by
        have heq : g 3 • v3 = -(g 0 • v0 + g 1 • v1 + g 2 • v2) := eq_neg_of_add_eq_zero_right hg
        rw [heq]; exact K4.neg_mem (K4.add_mem (K4.add_mem (K4.smul_mem _ (hK34 (hK23 hv0_K2)))
          (K4.smul_mem _ (hK34 hv1_K3))) (K4.smul_mem _ hv2_K4))
      have hv3_in := K4.smul_mem (g 3)⁻¹ hmem
      rw [smul_smul, inv_mul_cancel₀ h3, one_smul] at hv3_in; exact hv3_nK4 hv3_in
    rw [hg3, zero_smul, add_zero] at hg
    have hg2 : g 2 = 0 := by
      by_contra h2
      have hmem : g 2 • v2 ∈ K3 := by
        have heq : g 2 • v2 = -(g 0 • v0 + g 1 • v1) := eq_neg_of_add_eq_zero_right hg
        rw [heq]; exact K3.neg_mem (K3.add_mem (K3.smul_mem _ (hK23 hv0_K2)) (K3.smul_mem _ hv1_K3))
      have hv2_in := K3.smul_mem (g 2)⁻¹ hmem
      rw [smul_smul, inv_mul_cancel₀ h2, one_smul] at hv2_in; exact hv2_nK3 hv2_in
    rw [hg2, zero_smul, add_zero] at hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have hmem : g 1 • v1 ∈ K2 := by
        have heq : g 1 • v1 = -(g 0 • v0) := eq_neg_of_add_eq_zero_right hg
        rw [heq]; exact K2.neg_mem (K2.smul_mem _ hv0_K2)
      have hv1_in := K2.smul_mem (g 1)⁻¹ hmem
      rw [smul_smul, inv_mul_cancel₀ h1, one_smul] at hv1_in; exact hv1_nK2 hv1_in
    rw [hg1, zero_smul, add_zero] at hg
    have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hv0_ne
    intro i; fin_cases i; exact hg0; exact hg1; exact hg2; exact hg3
  have hv_top : ⊤ ≤ Submodule.span ℂ (Set.range vvec) := by
    have hsp : Submodule.span ℂ (Set.range vvec) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hv_li, Fintype.card_fin, hdimA2])
    rw [hsp]
  let b : Module.Basis (Fin 4) ℂ (QuadAlg R 2) := Module.Basis.mk hv_li hv_top
  have hb0 : b 0 = v0 := by simp [b, vvec]
  have hb1 : b 1 = v1 := by simp [b, vvec]
  have hb2 : b 2 = v2 := by simp [b, vvec]
  have hb3 : b 3 = v3 := by simp [b, vvec]
  -- Exact coordinate characterization of `K2, K3, K4` in basis `b`!
  have hK2_eq : K2 = Submodule.span ℂ {b 0} := by
    refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hb0 ▸ hv0_K2))) ?_).symm
    rw [finrank_span_singleton (hb0 ▸ hv0_ne), hdimK2]
  have hK3_eq : K3 = Submodule.span ℂ {b 0, b 1} := by
    have hle : Submodule.span ℂ ({b 0, b 1} : Set _) ≤ K3 := by
      rw [Submodule.span_le]; rintro _ (rfl | rfl); exact hK23 (hb0 ▸ hv0_K2); exact hb1 ▸ hv1_K3
    have hli01 : LinearIndependent ℂ ![b 0, b 1] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have h4 := Fintype.linearIndependent_iff.mp b.linearIndependent ![g 0, g 1, 0, 0] (by
        rw [Fin.sum_univ_four]; simpa [Fin.sum_univ_two] using hg)
      intro i; fin_cases i; exact h4 0; exact h4 1
    have hset : Submodule.span ℂ ({b 0, b 1} : Set _) = Submodule.span ℂ (Set.range ![b 0, b 1]) := by
      congr 1; exact range_vec2_ex _ _
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    rw [hset, finrank_span_eq_card hli01, Fintype.card_fin, hdimK3]
  have hK4_eq : K4 = Submodule.span ℂ {b 0, b 1, b 2} := by
    have hle : Submodule.span ℂ ({b 0, b 1, b 2} : Set _) ≤ K4 := by
      rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl)
      · exact hK34 (hK23 (hb0 ▸ hv0_K2))
      · exact hK34 (hb1 ▸ hv1_K3)
      · exact hb2 ▸ hv2_K4
    have hli012 : LinearIndependent ℂ ![b 0, b 1, b 2] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have h4 := Fintype.linearIndependent_iff.mp b.linearIndependent ![g 0, g 1, g 2, 0] (by
        rw [Fin.sum_univ_four]; simpa [Fin.sum_univ_three] using hg)
      intro i; fin_cases i; exact h4 0; exact h4 1; exact h4 2
    have hset : Submodule.span ℂ ({b 0, b 1, b 2} : Set _) = Submodule.span ℂ (Set.range ![b 0, b 1, b 2]) := by
      congr 1; exact range_vec3_ex _ _ _
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    rw [hset, finrank_span_eq_card hli012, Fintype.card_fin, hdimK4]
  have hcoord_K2 : ∀ u ∈ K2, ∀ i : Fin 4, i ≠ 0 → b.repr u i = 0 := fun u hu i hi => by
    rw [hK2_eq, Submodule.mem_span_singleton] at hu; rcases hu with ⟨α, rfl⟩
    simp [map_smul, Module.Basis.repr_self, hi.symm]
  have hcoord_K3 : ∀ u ∈ K3, b.repr u 2 = 0 ∧ b.repr u 3 = 0 := fun u hu => by
    rw [hK3_eq, Submodule.mem_span_pair] at hu; rcases hu with ⟨α, β, rfl⟩
    constructor <;> simp [map_add, map_smul, Module.Basis.repr_self]
  have hcoord_K4 : ∀ u ∈ K4, b.repr u 3 = 0 := fun u hu => by
    rw [hK4_eq] at hu
    have h1 : Submodule.span ℂ ({b 0, b 1, b 2} : Set _) ≤ LinearMap.ker (b.coord 3) := by
      rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl) <;>
        simp [LinearMap.mem_ker, Module.Basis.coord_apply, Module.Basis.repr_self]
    exact h1 hu
  -- Define matrix representation `Rmat a` of `ρ a` and cyclic vector `w = b.repr [z ⊗ z]`!
  let Rmat (a : Fin 3) : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j => b.repr (ρ a (b j)) i
  have hRmat_mulVec : ∀ (a : Fin 3) (u : QuadAlg R 2),
      Rmat a *ᵥ (fun j => b.repr u j) = fun i => b.repr (ρ a u) i := fun a u => by
    ext i
    have hrep := (b.sum_repr u).symm
    conv_rhs => rw [hrep, map_sum, map_sum]
    have hfs : (∑ j : Fin 4, b.repr (ρ a (b.repr u j • b j))) i =
        ∑ j : Fin 4, b.repr (ρ a (b.repr u j • b j)) i := by simp
    rw [hfs]
    simp only [Rmat, Matrix.mulVec, dotProduct, Matrix.of_apply, map_smul, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hRmat_prod : ∀ (a b' : Fin 3) (i j : Fin 4),
      (Rmat b' * Rmat a) i j = b.repr (ρ b' (ρ a (b j))) i := fun a b' i j => by
    have h1 := congr_fun (hRmat_mulVec b' (ρ a (b j))) i
    rw [← h1, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => rfl
  let u0 : QuadAlg R 2 := (QuadIdeal R 2).mkQ (fun s : Fin 2 → Fin 3 => z (s 0) * z (s 1))
  let w : Fin 4 → ℂ := fun j => b.repr u0 j
  have hρ_u0 : ∀ a b' : Fin 3, ρ b' (ρ a u0) = (QuadIdeal R 2).mkQ (Pi.single ![a, b'] 1) := fun a b' => by
    have hstep1 : ρ a u0 = (QuadIdeal R 2).mkQ (fun t : Fin 2 → Fin 3 => z (t 0) * (Pi.single a (1 : ℂ) : Qudit 3) (t 1)) := by
      apply eL.injective
      change eL (eL.symm (algMulR R 2 (Pi.single a 1) u0)) = algMulL R 2 z _
      rw [eL.apply_symm_apply, algMulR_mkQ, algMulL_mkQ]
      congr 1; ext s
      simp only [mulRQ, mulLQ, LinearMap.coe_mk, AddHom.coe_mk]
      have h0 : Fin.init s 0 = s 0 := rfl
      have h1 : Fin.init s 1 = Fin.tail s 0 := rfl
      have h2 : s (Fin.last 2) = Fin.tail s 1 := rfl
      rw [h0, h1, h2]; ring
    rw [hstep1]
    apply eL.injective
    change eL (eL.symm (algMulR R 2 (Pi.single b' 1) _)) = algMulL R 2 z _
    rw [eL.apply_symm_apply, algMulR_mkQ, algMulL_mkQ]
    congr 1; ext s
    simp only [mulRQ, mulLQ, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
    have h0 : Fin.init s 0 = s 0 := rfl
    have h1 : Fin.init s 1 = s 1 := rfl
    have h2 : s (Fin.last 2) = s 2 := rfl
    have hiff : Fin.tail s = ![a, b'] ↔ s 1 = a ∧ s 2 = b' := by
      constructor
      · intro heq; exact ⟨congr_fun heq 0, congr_fun heq 1⟩
      · rintro ⟨hs1, hs2⟩; funext k; fin_cases k; exact hs1; exact hs2
    rw [h0, h1, h2]
    by_cases hs1 : s 1 = a <;> by_cases hs2 : s 2 = b' <;> simp [hiff, hs1, hs2]
  have hKw_eval : ∀ (a b' : Fin 3) (i : Fin 4),
      ((Rmat b' * Rmat a) *ᵥ w) i = b.repr ((QuadIdeal R 2).mkQ (Pi.single ![a, b'] 1)) i := fun a b' i => by
    rw [← Matrix.mulVec_mulVec, hRmat_mulVec a u0, hRmat_mulVec b' (ρ a u0), hρ_u0 a b']
  -- Verify ALL 5 Hessenberg hypotheses: `hM_mem, hK_mem, hK_li, him_rk, hhess`!
  have hM_mem : ∀ (i : Fin 4), i ≠ 0 → ∀ (j : Fin 4), (fun p : Fin 3 × Fin 3 => (Rmat p.2 * Rmat p.1) i j) ∈ opKerQ h := by
    intro i hi j
    rw [mem_opKerQ_iff_forall_rowSpaceQ]; intro r hr
    -- Show `∑ p, r p • ρ p.2 (ρ p.1 (b j)) ∈ K2`!
    have hmemK2 : ∑ p : Fin 3 × Fin 3, r p • ρ p.2 (ρ p.1 (b j)) ∈ K2 := by
      rw [LinearMap.mem_ker]; change algMulL R 3 z (algMulL R 2 z _) = 0
      rw [map_sum, map_sum]
      have hterm : ∀ p : Fin 3 × Fin 3,
          algMulL R 3 z (algMulL R 2 z (r p • ρ p.2 (ρ p.1 (b j)))) =
            r p • algMulR R 3 (Pi.single p.2 1) (algMulR R 2 (Pi.single p.1 1) (b j)) := fun p => by
        rw [map_smul, map_smul]; congr 1
        have h1 : algMulL R 2 z (ρ p.2 (ρ p.1 (b j))) = algMulR R 2 (Pi.single p.2 1) (ρ p.1 (b j)) :=
          eL.apply_symm_apply _
        rw [h1, algMul_assoc_all R z (Pi.single p.2 1)]
        have h2 : algMulL R 2 z (ρ p.1 (b j)) = algMulR R 2 (Pi.single p.1 1) (b j) :=
          eL.apply_symm_apply _
        rw [h2]
      simp_rw [hterm]
      exact sum_algMulR_quadRel_eq_zero R hr (b j)
    have hz := hcoord_K2 _ hmemK2 i hi
    rw [map_sum] at hz
    have hfs : (∑ p : Fin 3 × Fin 3, b.repr (r p • ρ p.2 (ρ p.1 (b j)))) i =
        ∑ p : Fin 3 × Fin 3, r p * (Rmat p.2 * Rmat p.1) i j := by
      have h1 : (∑ p : Fin 3 × Fin 3, b.repr (r p • ρ p.2 (ρ p.1 (b j)))) i =
          ∑ p : Fin 3 × Fin 3, b.repr (r p • ρ p.2 (ρ p.1 (b j))) i := by simp
      rw [h1]; refine Finset.sum_congr rfl fun p _ => by rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hRmat_prod]
    rw [hfs] at hz; exact hz
  have hK_mem : ∀ i : Fin 4, (fun p : Fin 3 × Fin 3 => ((Rmat p.2 * Rmat p.1) *ᵥ w) i) ∈ opKerQ h := by
    intro i; rw [mem_opKerQ_iff_forall_rowSpaceQ]; intro r hr
    have hsum_zero : ∑ p : Fin 3 × Fin 3, r p • (QuadIdeal R 2).mkQ (Pi.single ![p.1, p.2] 1) = 0 := by
      have hcomb : (∑ p : Fin 3 × Fin 3, r p • (QuadIdeal R 2).mkQ (Pi.single ![p.1, p.2] 1)) =
          (QuadIdeal R 2).mkQ (∑ p : Fin 3 × Fin 3, r p • Pi.single ![p.1, p.2] 1) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun p _ => (map_smul _ _ _).symm
      rw [hcomb, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      have heq : (∑ p : Fin 3 × Fin 3, r p • Pi.single ![p.1, p.2] (1 : ℂ)) =
          embedRelQ (0 : Fin 2) (by decide) ![0, 0] r := by
        ext s
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, embedRelQ]
        split_ifs with hcond
        · rw [Finset.sum_eq_single (s 0, s 1)]
          · have hs : ![s 0, s 1] = s := by funext k; fin_cases k <;> rfl
            simp [hs]
          · intro p _ hp
            have hne : s ≠ ![p.1, p.2] := fun e => hp (Prod.ext (congr_fun e 0).symm (congr_fun e 1).symm)
            simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · exact absurd (fun k h0 h1 => by fin_cases k; exact absurd rfl h0; exact absurd (Fin.ext rfl) h1) hcond
      rw [heq]; exact Submodule.subset_span ⟨0, by decide, ![0, 0], r, hr, rfl⟩
    have hcoord := congr_arg (fun u => b.repr u i) hsum_zero
    rw [map_zero, map_sum] at hcoord
    have hfs : (∑ p : Fin 3 × Fin 3, b.repr (r p • (QuadIdeal R 2).mkQ (Pi.single ![p.1, p.2] 1))) i =
        ∑ p : Fin 3 × Fin 3, r p * ((Rmat p.2 * Rmat p.1) *ᵥ w) i := by
      have h1 : (∑ p : Fin 3 × Fin 3, b.repr (r p • (QuadIdeal R 2).mkQ (Pi.single ![p.1, p.2] 1))) i =
          ∑ p : Fin 3 × Fin 3, b.repr (r p • (QuadIdeal R 2).mkQ (Pi.single ![p.1, p.2] 1)) i := by simp
      rw [h1]; refine Finset.sum_congr rfl fun p _ => by
        rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hKw_eval p.1 p.2 i]
    rw [hfs] at hcoord; exact hcoord
  have hK_li : LinearIndependent ℂ (fun i : Fin 4 => (fun p : Fin 3 × Fin 3 => ((Rmat p.2 * Rmat p.1) *ᵥ w) i)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    let φ : QuadAlg R 2 →ₗ[ℂ] ℂ := ∑ i : Fin 4, g i • b.coord i
    have hφ_basis : ∀ p : Fin 3 × Fin 3, φ ((QuadIdeal R 2).mkQ (Pi.single ![p.1, p.2] 1)) = 0 := fun p => by
      have h1 := congr_fun hg p
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hKw_eval p.1 p.2] at h1
      simpa [φ, LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply] using h1
    have hφ_all : ∀ u : QuadAlg R 2, φ u = 0 := fun u => by
      obtain ⟨ψ, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R 2) u
      have hψ : ψ = ∑ p : Fin 3 × Fin 3, ψ ![p.1, p.2] • Pi.single ![p.1, p.2] (1 : ℂ) := by
        ext s; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        rw [Finset.sum_eq_single (s 0, s 1)]
        · have hs : ![s 0, s 1] = s := by funext k; fin_cases k <;> rfl
          simp [hs]
        · intro p _ hp
          have hne : s ≠ ![p.1, p.2] := fun e => hp (Prod.ext (congr_fun e 0).symm (congr_fun e 1).symm)
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hψ, map_sum, map_sum]
      exact Finset.sum_eq_zero fun p _ => by rw [map_smul, map_smul, hφ_basis p, smul_zero]
    intro j
    have hj := hφ_all (b j)
    simpa [φ, LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply] using hj
  have him_rk : ∀ c : Fin 4 → ℂ, (∀ a : Fin 3, ∀ j : Fin 4, ∑ i : Fin 4, c i * Rmat a i j = 0) → c = 0 := by
    intro c hc
    let φ : QuadAlg R 2 →ₗ[ℂ] ℂ := ∑ i : Fin 4, c i • b.coord i
    have hφ_ρ : ∀ a : Fin 3, ∀ u : QuadAlg R 2, φ (ρ a u) = 0 := fun a u => by
      rw [← b.sum_repr u, map_sum, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, map_smul]
      have hj : φ (ρ a (b j)) = 0 := by
        simpa [φ, Rmat, LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply] using hc a j
      rw [hj, smul_zero]
    have hspan_ρ : (⨆ a : Fin 3, LinearMap.range (ρ a)) = ⊤ := by
      rw [eq_top_iff]; intro v _
      have hv3 : eL v ∈ ⨆ a : Fin 3, LinearMap.range (algMulR R 2 (Pi.single a 1)) := by
        rw [algMulR_iSup_range_eq_top]; trivial
      have hmap := Submodule.mem_map_of_mem (f := eL.symm.toLinearMap) hv3
      rw [Submodule.map_iSup] at hmap
      have heq_v : eL.symm.toLinearMap (eL v) = v := eL.symm_apply_apply v
      rw [heq_v] at hmap
      have hle_iSup : (⨆ a : Fin 3, Submodule.map eL.symm.toLinearMap (LinearMap.range (algMulR R 2 (Pi.single a 1)))) ≤
          ⨆ a : Fin 3, LinearMap.range (ρ a) := iSup_le fun a => by
        rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact Submodule.mem_iSup_of_mem a ⟨x, rfl⟩
      exact hle_iSup hmap
    have hle_ker : (⊤ : Submodule ℂ (QuadAlg R 2)) ≤ LinearMap.ker φ := by
      rw [← hspan_ρ]; refine iSup_le fun a => ?_; rintro _ ⟨u, rfl⟩; exact hφ_ρ a u
    ext j
    have hj : φ (b j) = 0 := hle_ker trivial
    simpa [φ, LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply] using hj
  have hhess : ∀ a : Fin 3, Rmat a 2 0 = 0 ∧ Rmat a 3 0 = 0 ∧ Rmat a 3 1 = 0 := fun a =>
    ⟨(hcoord_K3 (ρ a (b 0)) (hρ_K2 a (b 0) (hb0 ▸ hv0_K2))).1,
     (hcoord_K3 (ρ a (b 0)) (hρ_K2 a (b 0) (hb0 ▸ hv0_K2))).2,
     hcoord_K4 (ρ a (b 1)) (hρ_K3 a (b 1) (hb1 ▸ hv1_K3))⟩
  -- Subdiagonal vectors `α, β, γ : Qudit 3` are ALL nonzero (else `K2`, `K3`, or `K4` is `ρ`-invariant)!
  let α : Qudit 3 := fun a => Rmat a 1 0
  let β : Qudit 3 := fun a => Rmat a 2 1
  let γ : Qudit 3 := fun a => Rmat a 3 2
  have hα_ne : α ≠ 0 := by
    intro h0; apply hK2_inv; intro a u hu
    rw [hK2_eq, Submodule.mem_span_singleton] at hu; rcases hu with ⟨c, rfl⟩
    rw [map_smul, hK2_eq]; refine Submodule.smul_mem _ c ?_
    have hrep := (b.sum_repr (ρ a (b 0))).symm
    rw [Fin.sum_univ_four, show b.repr (ρ a (b 0)) 1 = 0 from congr_fun h0 a,
      show b.repr (ρ a (b 0)) 2 = 0 from (hhess a).1, show b.repr (ρ a (b 0)) 3 = 0 from (hhess a).2.1,
      zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero] at hrep
    rw [hrep]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hβ_ne : β ≠ 0 := by
    intro h0; apply hK3_inv; intro a u hu
    rw [hK3_eq, Submodule.mem_span_pair] at hu; rcases hu with ⟨c0, c1, rfl⟩
    rw [map_add, map_smul, map_smul]
    refine K3.add_mem (K3.smul_mem _ (hρ_K2 a (b 0) (hb0 ▸ hv0_K2))) (K3.smul_mem _ ?_)
    have hrep := (b.sum_repr (ρ a (b 1))).symm
    rw [Fin.sum_univ_four, show b.repr (ρ a (b 1)) 2 = 0 from congr_fun h0 a,
      show b.repr (ρ a (b 1)) 3 = 0 from (hhess a).2.2, zero_smul, zero_smul, add_zero, add_zero] at hrep
    rw [hrep, hK3_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
  have hγ_ne : γ ≠ 0 := by
    intro h0; apply hK4_inv; intro a u hu
    rw [hK4_eq] at hu
    have hsub : Submodule.span ℂ ({b 0, b 1, b 2} : Set _) ≤ K4.comap (ρ a) := by
      rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl)
      · exact hK34 (hρ_K2 a (b 0) (hb0 ▸ hv0_K2))
      · exact hρ_K3 a (b 1) (hb1 ▸ hv1_K3)
      · change ρ a (b 2) ∈ K4
        have hrep := (b.sum_repr (ρ a (b 2))).symm
        rw [Fin.sum_univ_four, show b.repr (ρ a (b 2)) 3 = 0 from congr_fun h0 a, zero_smul, add_zero] at hrep
        rw [hrep, hK4_eq]
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inl rfl)))))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr rfl))))
    exact hsub hu
  -- Notice `M 2 0 = α ⊗ β ∈ opKerQ h` and `M 3 1 = β ⊗ γ ∈ opKerQ h`!
  have hαβ_mem : (fun p : Fin 3 × Fin 3 => α p.1 * β p.2) ∈ opKerQ h := by
    have heq : (fun p : Fin 3 × Fin 3 => α p.1 * β p.2) = fun p => (Rmat p.2 * Rmat p.1) 2 0 := by
      ext ⟨a, b'⟩; simp only [α, β, Matrix.mul_apply, Fin.sum_univ_four, (hhess a).1, (hhess a).2.1, (hhess b').1]; ring
    rw [heq]; exact hM_mem 2 (by decide) 0
  have hβγ_mem : (fun p : Fin 3 × Fin 3 => β p.1 * γ p.2) ∈ opKerQ h := by
    have heq : (fun p : Fin 3 × Fin 3 => β p.1 * γ p.2) = fun p => (Rmat p.2 * Rmat p.1) 3 1 := by
      ext ⟨a, b'⟩; simp only [β, γ, Matrix.mul_apply, Fin.sum_univ_four, (hhess a).2.2, (hhess b').2.1, (hhess b').2.2]; ring
    rw [heq]; exact hM_mem 3 (by decide) 1
  -- Pairwise dependence gives instant period-1 or period-2 product state!
  by_cases hαβ_dep : ∃ c : ℂ, β = c • α
  · rcases hαβ_dep with ⟨c, hc⟩
    have hc_ne : c ≠ 0 := fun h0 => hβ_ne (by rw [hc, h0, zero_smul])
    have hαα : tensorVecQ α α ∈ opKerQ h := by
      have h1 := (opKerQ h).smul_mem c⁻¹ hαβ_mem
      convert h1 using 1; ext ⟨a, b'⟩; simp [tensorVecQ, hc]; field_simp [hc_ne]
    exact (prodStateQ_ff_all_geometries h ⟨α, hα_ne, hαα⟩).1
  by_cases hβγ_dep : ∃ c : ℂ, γ = c • β
  · rcases hβγ_dep with ⟨c, hc⟩
    have hc_ne : c ≠ 0 := fun h0 => hγ_ne (by rw [hc, h0, zero_smul])
    have hββ : tensorVecQ β β ∈ opKerQ h := by
      have h1 := (opKerQ h).smul_mem c⁻¹ hβγ_mem
      convert h1 using 1; ext ⟨a, b'⟩; simp [tensorVecQ, hc]; field_simp [hc_ne]
    exact (prodStateQ_ff_all_geometries h ⟨β, hβ_ne, hββ⟩).1
  by_cases hαγ_dep : ∃ c : ℂ, γ = c • α
  · rcases hαγ_dep with ⟨c, hc⟩
    have hc_ne : c ≠ 0 := fun h0 => hγ_ne (by rw [hc, h0, zero_smul])
    have hβα : (fun p : Fin 3 × Fin 3 => β p.1 * α p.2) ∈ opKerQ h := by
      have h1 := (opKerQ h).smul_mem c⁻¹ hβγ_mem
      convert h1 using 1; ext ⟨a, b'⟩; simp [hc]; field_simp [hc_ne]
    exact period2_prodState_imp_ff hα_ne hβ_ne hαβ_mem hβα
  -- Now `α, β` are linearly independent, and neither `γ ∈ span {α}` nor `γ ∈ span {β}`!
  have hαβ_li : LinearIndependent ℂ ![α, β] := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
    by_cases hg1 : g 1 = 0
    · rw [hg1, zero_smul, add_zero] at hg
      have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hα_ne
      intro i; fin_cases i; exact hg0; exact hg1
    · exfalso; apply hαβ_dep; refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
      have h1 := congr_arg ((g 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hg)
      rw [smul_smul, inv_mul_cancel₀ hg1, one_smul, smul_neg, smul_smul] at h1
      simpa [neg_mul] using h1
  -- Split on NF1 (`α, β, γ` linearly independent) vs NF2 (`γ = c0 • α + c1 • β`, `c0 ≠ 0 ∧ c1 ≠ 0`)!
  by_cases hli3 : LinearIndependent ℂ ![α, β, γ]
  · -- **NF1**: `E0` has columns `α, β, γ`, `E := E0⁻¹`, so `E *ᵥ α = e₀, E *ᵥ β = e₁, E *ᵥ γ = e₂`!
    let E0 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (![α, β, γ] j) i
    have hE0 : IsUnit E0.det := isUnit_det_of_cols_li α β γ hli3
    let E : Matrix (Fin 3) (Fin 3) ℂ := E0⁻¹
    have hE : IsUnit E.det := by
      have h1 : E.det * E0.det = 1 := by rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ hE0, Matrix.det_one]
      exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h1)
    have hEinv : IsUnit E⁻¹.det := by
      have h1 : E⁻¹.det * E.det = 1 := by rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ hE, Matrix.det_one]
      exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h1)
    obtain ⟨hM', hK', hli', him', hh', hsd'⟩ :=
      hessenberg_phys_change h E hE Rmat w hM_mem hK_mem hK_li him_rk hhess
    have hcol : ∀ j : Fin 3, E *ᵥ (![α, β, γ] j) = Pi.single j 1 := fun j => by
      have h1 : E0 *ᵥ Pi.single j (1 : ℂ) = ![α, β, γ] j := by
        ext i; simp [E0, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hE0, Matrix.one_mulVec]
    have hff' := hessenberg_nf1_ungauged_ff (localBasisOp3 h E⁻¹)
      (by rw [finrank_opKerQ_localBasisOp3 h E⁻¹ hEinv, hdimK])
      (by rw [finrank_gs_localBasisOp3 h E⁻¹ hEinv, hdim3])
      ((isFF1DOpenQ_localBasisOp3_iff h E⁻¹ hEinv 6).mpr h6)
      (fun a => ∑ k : Fin 3, E a k • Rmat k) w hM' hK' hli' him' hh'
      ⟨by simpa [(hsd' 0).1] using congr_fun (hcol 0) 0,
       by simpa [(hsd' 1).1] using congr_fun (hcol 0) 1,
       by simpa [(hsd' 2).1] using congr_fun (hcol 0) 2⟩
      ⟨by simpa [(hsd' 0).2.1] using congr_fun (hcol 1) 0,
       by simpa [(hsd' 1).2.1] using congr_fun (hcol 1) 1,
       by simpa [(hsd' 2).2.1] using congr_fun (hcol 1) 2⟩
      ⟨by simpa [(hsd' 0).2.2] using congr_fun (hcol 2) 0,
       by simpa [(hsd' 1).2.2] using congr_fun (hcol 2) 1,
       by simpa [(hsd' 2).2.2] using congr_fun (hcol 2) 2⟩
    intro L; exact (isFF1DOpenQ_localBasisOp3_iff h E⁻¹ hEinv L).mp (hff' L)
  · -- **NF2**: `γ = c0 • α + c1 • β` with `c0 ≠ 0, c1 ≠ 0`!
    have hγ_span : ∃ c0 c1 : ℂ, c0 ≠ 0 ∧ c1 ≠ 0 ∧ γ = c0 • α + c1 • β := by
      rw [Fintype.linearIndependent_iff] at hli3; push Not at hli3
      rcases hli3 with ⟨g, hg, i₀, hi₀⟩
      rw [Fin.sum_univ_three] at hg
      have hg2 : g 2 ≠ 0 := by
        intro h2; rw [h2, zero_smul, add_zero] at hg
        have h01 := Fintype.linearIndependent_iff.mp hαβ_li ![g 0, g 1] (by rw [Fin.sum_univ_two]; exact hg)
        fin_cases i₀; exact hi₀ (h01 0); exact hi₀ (h01 1); exact hi₀ h2
      have hγ_eq : γ = (-(g 2)⁻¹ * g 0) • α + (-(g 2)⁻¹ * g 1) • β := by
        have h1 := congr_arg ((g 2)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hg)
        rw [smul_smul, inv_mul_cancel₀ hg2, one_smul, smul_neg, smul_add, neg_add, smul_smul, smul_smul] at h1
        simpa [neg_mul] using h1
      have hc0 : -(g 2)⁻¹ * g 0 ≠ 0 := fun h0 => hβγ_dep ⟨-(g 2)⁻¹ * g 1, by simpa [h0] using hγ_eq⟩
      have hc1 : -(g 2)⁻¹ * g 1 ≠ 0 := fun h0 => hαγ_dep ⟨-(g 2)⁻¹ * g 0, by simpa [h0] using hγ_eq⟩
      exact ⟨-(g 2)⁻¹ * g 0, -(g 2)⁻¹ * g 1, hc0, hc1, hγ_eq⟩
    rcases hγ_span with ⟨c0, c1, hc0, hc1, hγ_eq⟩
    -- Pick `v2 ∉ span {α, β}`, form invertible `E0` with columns `c0 • α, c1 • β, v2`, and `E := E0⁻¹`!
    let Sαβ : Submodule ℂ (Qudit 3) := Submodule.span ℂ (Set.range ![α, β])
    have hSαβ_ne : Sαβ ≠ ⊤ := fun htop => by
      have h2 : Module.finrank ℂ Sαβ = 2 := by rw [finrank_span_eq_card hαβ_li, Fintype.card_fin]
      rw [htop, finrank_top] at h2; simp [Qudit] at h2
    have hex_v2 : ∃ u : Qudit 3, u ∉ Sαβ := by
      by_contra hall; push Not at hall; exact hSαβ_ne (eq_top_iff.mpr fun u _ => hall u)
    rcases hex_v2 with ⟨u, hu_nS⟩
    have hcols_li : LinearIndependent ℂ ![c0 • α, c1 • β, u] := by
      rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_three] at hg
      have hg2 : g 2 = 0 := by
        by_contra h2
        have hmem : g 2 • u ∈ Sαβ := by
          have heq : g 2 • u = -(g 0 • (c0 • α) + g 1 • (c1 • β)) := eq_neg_of_add_eq_zero_right hg
          rw [heq]; exact Sαβ.neg_mem (Sαβ.add_mem (Sαβ.smul_mem _ (Sαβ.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩)))
            (Sαβ.smul_mem _ (Sαβ.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))))
        have hu_in := Sαβ.smul_mem (g 2)⁻¹ hmem
        rw [smul_smul, inv_mul_cancel₀ h2, one_smul] at hu_in; exact hu_nS hu_in
      simp only [hg2, zero_smul, add_zero, vec3_0, vec3_1, smul_smul] at hg
      have h01 := Fintype.linearIndependent_iff.mp hαβ_li ![g 0 * c0, g 1 * c1] (by rw [Fin.sum_univ_two]; exact hg)
      intro i; fin_cases i
      · exact (mul_eq_zero.mp (h01 0)).resolve_right hc0
      · exact (mul_eq_zero.mp (h01 1)).resolve_right hc1
      · exact hg2
    let E0 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (![c0 • α, c1 • β, u] j) i
    have hE0 : IsUnit E0.det := isUnit_det_of_cols_li (c0 • α) (c1 • β) u hcols_li
    let E : Matrix (Fin 3) (Fin 3) ℂ := E0⁻¹
    have hE : IsUnit E.det := by
      have h1 : E.det * E0.det = 1 := by rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ hE0, Matrix.det_one]
      exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h1)
    have hEinv : IsUnit E⁻¹.det := by
      have h1 : E⁻¹.det * E.det = 1 := by rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ hE, Matrix.det_one]
      exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h1)
    obtain ⟨hM', hK', hli', him', hh', hsd'⟩ :=
      hessenberg_phys_change h E hE Rmat w hM_mem hK_mem hK_li him_rk hhess
    have hcol : ∀ j : Fin 3, E *ᵥ (![c0 • α, c1 • β, u] j) = Pi.single j 1 := fun j => by
      have h1 : E0 *ᵥ Pi.single j (1 : ℂ) = ![c0 • α, c1 • β, u] j := by
        ext i; simp [E0, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hE0, Matrix.one_mulVec]
    have hEα : E *ᵥ α = c0⁻¹ • Pi.single 0 1 := by
      have h1 := congr_arg (c0⁻¹ • ·) (hcol 0)
      simpa [Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hc0] using h1
    have hEβ : E *ᵥ β = c1⁻¹ • Pi.single 1 1 := by
      have h1 := congr_arg (c1⁻¹ • ·) (hcol 1)
      simpa [Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hc1] using h1
    have hEγ : E *ᵥ γ = Pi.single 0 1 + Pi.single 1 1 := by
      rw [hγ_eq, Matrix.mulVec_add]; exact congr_arg₂ (· + ·) (hcol 0) (hcol 1)
    -- Diagonal rescaling `D = diag(1, c0, c0 * c1, c0 * c1)` puts subdiagonals into exact NF2!
    let D : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![1, c0, c0 * c1, c0 * c1]
    let Dinv : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![1, c0⁻¹, (c0 * c1)⁻¹, (c0 * c1)⁻¹]
    have hDD : D * Dinv = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [hc0] <;> field_simp [hc0, hc1]
    have hDiD : Dinv * D = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [hc0] <;> field_simp [hc0, hc1]
    have hD_up : ∀ i j : Fin 4, j < i → D i j = 0 := fun i j hji => Matrix.diagonal_apply_ne _ (ne_of_gt hji)
    have hDi_up : ∀ i j : Fin 4, j < i → Dinv i j = 0 := fun i j hji => Matrix.diagonal_apply_ne _ (ne_of_gt hji)
    let R' := fun a => ∑ k : Fin 3, E a k • Rmat k
    obtain ⟨hM2, hK2, hli2, him2, hh2, hsd2⟩ :=
      hessenberg_upper_conj (localBasisOp3 h E⁻¹) R' w hM' hK' hli' him' hh' D Dinv hDD hDiD hD_up hDi_up
    have hsd_eq : ∀ a : Fin 3,
        (D * R' a * Dinv) 1 0 = D 1 1 * (E *ᵥ α) a * Dinv 0 0 ∧
        (D * R' a * Dinv) 2 1 = D 2 2 * (E *ᵥ β) a * Dinv 1 1 ∧
        (D * R' a * Dinv) 3 2 = D 3 3 * (E *ᵥ γ) a * Dinv 2 2 := fun a =>
      ⟨(hsd2 a).1.trans (congr_arg (fun t => D 1 1 * t * Dinv 0 0) (hsd' a).1),
       (hsd2 a).2.1.trans (congr_arg (fun t => D 2 2 * t * Dinv 1 1) (hsd' a).2.1),
       (hsd2 a).2.2.trans (congr_arg (fun t => D 3 3 * t * Dinv 2 2) (hsd' a).2.2)⟩
    have hff' := hessenberg_nf2_ungauged_ff (localBasisOp3 h E⁻¹)
      (by rw [finrank_opKerQ_localBasisOp3 h E⁻¹ hEinv, hdimK])
      (by rw [finrank_gs_localBasisOp3 h E⁻¹ hEinv, hdim3])
      (fun a => D * R' a * Dinv) (D *ᵥ w) hM2 hK2 hli2 him2 hh2
      ⟨(hsd_eq 0).1.trans (by simp [D, Dinv, congr_fun hEα 0, mul_inv_cancel₀ hc0]),
       (hsd_eq 1).1.trans (by simp [D, Dinv, congr_fun hEα 1]),
       (hsd_eq 2).1.trans (by simp [D, Dinv, congr_fun hEα 2])⟩
      ⟨(hsd_eq 0).2.1.trans (by simp [D, Dinv, congr_fun hEβ 0]),
       (hsd_eq 1).2.1.trans (by simp [D, Dinv, congr_fun hEβ 1]; field_simp [hc0, hc1]),
       (hsd_eq 2).2.1.trans (by simp [D, Dinv, congr_fun hEβ 2])⟩
      ⟨(hsd_eq 0).2.2.trans (by simp [D, Dinv, congr_fun hEγ 0]; field_simp [hc0, hc1]),
       (hsd_eq 1).2.2.trans (by simp [D, Dinv, congr_fun hEγ 1]; field_simp [hc0, hc1]),
       (hsd_eq 2).2.2.trans (by simp [D, Dinv, congr_fun hEγ 2])⟩
    intro L; exact (isFF1DOpenQ_localBasisOp3_iff h E⁻¹ hEinv L).mp (hff' L)

/-- Duality bridge: when `dim K = 4` and `dim G_3 = 4`, if `cFirst(z)` is injective on `G_3`,
    then `algMulL (rowSpaceQ h) 2 z : A_2 → A_3` is bijective! -/
private lemma algMulL2_bijective_of_cFirst_inj (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 4)
    (hdim3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 4)
    (z : Qudit 3)
    (hcF : ∀ Φ ∈ GroundSpace1DOpenQ h 3,
      (fun p : Fin 3 × Fin 3 => ∑ a : Fin 3, z a * Φ ![a, p.1, p.2]) = 0 → Φ = 0) :
    Function.Bijective (algMulL (rowSpaceQ h) 2 z) := by
  classical
  let R := rowSpaceQ h
  have hdimA2 : Module.finrank ℂ (QuadAlg R 2) = 4 := by
    rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg, finrank_groundSpace1DOpenQ_two_eq_opKerQ, hdimK]
  have hdimA3 : Module.finrank ℂ (QuadAlg R 3) = 4 := by
    rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg, hdim3]
  have hsurj : Function.Surjective (algMulL R 2 z) := by
    rw [← LinearMap.range_eq_top]; by_contra hne
    -- Build the exact duality isomorphism `evG3 : G_3(h) ≃ₗ Dual (QuadAlg R 3)`!
    let evG3 : GroundSpace1DOpenQ h 3 →ₗ[ℂ] Module.Dual ℂ (QuadAlg R 3) :=
      { toFun := fun Φ =>
          (QuadIdeal R 3).liftQ
            { toFun := fun w => w ⬝ᵥ Φ.val
              map_add' := fun _ _ => add_dotProduct _ _ _
              map_smul' := fun _ _ => smul_dotProduct _ _ _ }
            (fun w hw => dotProduct_eq_zero_of_mem_quadIdeal h hw Φ.2)
        map_add' := fun Φ₁ Φ₂ => LinearMap.ext fun u => by
          obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R 3) u
          exact dotProduct_add w Φ₁.val Φ₂.val
        map_smul' := fun c Φ => LinearMap.ext fun u => by
          obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R 3) u
          exact dotProduct_smul c w Φ.val }
    have hev_inj : Function.Injective evG3 := by
      rw [injective_iff_map_eq_zero]; intro Φ h0; apply Subtype.ext; ext s
      have hs := congr_arg (fun f : Module.Dual ℂ (QuadAlg R 3) => f ((QuadIdeal R 3).mkQ (Pi.single s 1))) h0
      simpa [evG3, dotProduct, Pi.single_apply] using hs
    have hev_surj : Function.Surjective evG3 :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
        rw [Subspace.dual_finrank_eq, hdim3, hdimA3])).mp hev_inj
    -- Pick a nonzero functional `φ : Dual (QuadAlg R 3)` vanishing on `range (algMulL R 2 z)`!
    let rng := LinearMap.range (algMulL R 2 z)
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl rng
    have hU_ne : U ≠ ⊥ := fun hb => hne (by have := hU.sup_eq_top; rwa [hb, sup_bot_eq] at this)
    obtain ⟨u0, hu0_U, hu0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne
    let bU := Module.finBasis ℂ U
    have hex_i : ∃ i, bU.repr ⟨u0, hu0_U⟩ i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hu0_ne (congr_arg Subtype.val (bU.repr.injective (show bU.repr ⟨u0, hu0_U⟩ = bU.repr 0 from
        Finsupp.ext fun i => by rw [map_zero]; exact hall i)))
    rcases hex_i with ⟨i0, hi0⟩
    let φ : Module.Dual ℂ (QuadAlg R 3) :=
      bU.coord i0 ∘ₗ LinearMap.snd ℂ rng U ∘ₗ (Submodule.prodEquivOfIsCompl rng U hU).symm.toLinearMap
    have hφ_rng : ∀ u ∈ rng, φ u = 0 := fun u hu => by
      have h1 : (Submodule.prodEquivOfIsCompl rng U hU).symm u = (⟨u, hu⟩, 0) :=
        (Submodule.prodEquivOfIsCompl rng U hU).injective (by rw [LinearEquiv.apply_symm_apply]; simp)
      change bU.coord i0 ((LinearMap.snd ℂ rng U) ((Submodule.prodEquivOfIsCompl rng U hU).symm u)) = 0
      rw [h1, LinearMap.snd_apply, map_zero]
    have hφ_ne : φ ≠ 0 := by
      intro h0
      have h1 : (Submodule.prodEquivOfIsCompl rng U hU).symm u0 = (0, ⟨u0, hu0_U⟩) :=
        (Submodule.prodEquivOfIsCompl rng U hU).injective (by rw [LinearEquiv.apply_symm_apply]; simp)
      have hval := congr_arg (fun f : Module.Dual ℂ (QuadAlg R 3) => f u0) h0
      change bU.coord i0 ((LinearMap.snd ℂ rng U) ((Submodule.prodEquivOfIsCompl rng U hU).symm u0)) = 0 at hval
      rw [h1, LinearMap.snd_apply, Module.Basis.coord_apply] at hval
      exact hi0 hval
    obtain ⟨Φ, hΦ_eq⟩ := hev_surj φ
    have hΦ_ne : Φ.val ≠ 0 := fun h0 => hφ_ne (by rw [← hΦ_eq, show Φ = 0 from Subtype.ext h0, map_zero])
    have hcF0 : (fun p : Fin 3 × Fin 3 => ∑ a : Fin 3, z a * Φ.val ![a, p.1, p.2]) = 0 := by
      ext ⟨b, c⟩
      have h0 : evG3 Φ (algMulL R 2 z ((QuadIdeal R 2).mkQ (Pi.single ![b, c] 1))) = 0 := by
        rw [hΦ_eq]; exact hφ_rng _ ⟨_, rfl⟩
      change mulLQ z (Pi.single ![b, c] (1 : ℂ)) ⬝ᵥ Φ.val = 0 at h0
      change (∑ a : Fin 3, z a * Φ.val ![a, b, c]) = 0
      rw [← h0]; symm; simp only [dotProduct, mulLQ, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
      let e3 : (Fin 3 → Fin 3) ≃ Fin 3 × (Fin 2 → Fin 3) :=
        { toFun := fun s => (s 0, Fin.tail s), invFun := fun p => Fin.cons p.1 p.2,
          left_inv := fun s => Fin.cons_self_tail s, right_inv := fun ⟨_, _⟩ => by ext <;> simp }
      rw [Fintype.sum_equiv e3 _ (fun p => z p.1 * (if p.2 = ![b, c] then 1 else 0) * Φ.val (Fin.cons p.1 p.2))
        (fun s => by simp [e3, Fin.cons_self_tail]), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single ![b, c]]
      · have hc_eq : Fin.cons (α := fun _ => Fin 3) a ![b, c] = ![a, b, c] := by funext k; fin_cases k <;> rfl
        simp [hc_eq]
      · intro t _ ht; simp [ht]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    exact hΦ_ne (hcF Φ.val Φ.2 hcF0)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hdimA2, hdimA3])).mpr hsurj, hsurj⟩

/-! ### Part 5: Flagship Unconditional Qutrit Rank-5 (`dim K = 4`) 1D Open Cutoff `= 6` -/

/-- **Flagship Theorem (`dim K = 4`, 1D Open Cutoff `= 6`)**:
    For EVERY two-qutrit interaction `h : TwoQuditOp 3` with `dim (opKerQ h) = 4`,
    1D open frustration-freeness at `L = 6` unconditionally implies 1D open frustration-freeness
    on EVERY chain length `L : ℕ`! -/
theorem qutrit_dimK_four_1d_open_cutoff_upper (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 4) (h6 : IsFF1DOpenQ h 6) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  by_cases h3le2 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 2
  · exact ff6_dim_le_two_branch_ff h h6 (Or.inl h3le2)
  by_cases h3eq3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 3
  · exact qutrit_dimK_four_g3_three_complete_ff h hdimK h3eq3 (Or.inl h6)
  have h5 : IsFF1DOpenQ h 5 := isFF1DOpenQ_mono (by decide : 5 ≤ 6) h6
  by_cases h3ge5 : 5 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3)
  · exact qutrit_dimK_four_g3_ge_four_both_sing_ff h hdimK (by omega) h5
      (bothSing3_of_finrank_ge_five h hdimK h3ge5)
  have hdim3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 4 := by omega
  by_cases hboth : BothSing3 h
  · exact qutrit_dimK_four_g3_ge_four_both_sing_ff h hdimK (by omega) h5 hboth
  · by_cases hL : ∀ z : Qudit 3, ∃ Φ ∈ GroundSpace1DOpenQ h 3, Φ ≠ 0 ∧
        (fun p : Fin 3 × Fin 3 => ∑ a : Fin 3, z a * Φ ![a, p.1, p.2]) = 0
    · -- Right side has an injective `cLast(z)` → `revOp h` has bijective `algMulL 2 z`!
      have hR : ¬ ∀ z : Qudit 3, ∃ Φ ∈ GroundSpace1DOpenQ h 3, Φ ≠ 0 ∧
          (fun p : Fin 3 × Fin 3 => ∑ c : Fin 3, z c * Φ ![p.1, p.2, c]) = 0 :=
        fun hR => hboth ⟨hL, hR⟩
      push Not at hR
      rcases hR with ⟨z, hz⟩
      have hbij_rev : Function.Bijective (algMulL (rowSpaceQ (revOp h)) 2 z) := by
        refine algMulL2_bijective_of_cFirst_inj (revOp h) (by rw [finrank_opKerQ_revOp_b4, hdimK])
          (by rw [finrank_gs_revOp_b4, hdim3]) z fun Ψ hΨ hcF0 => ?_
        have hrr : revOp (revOp h) = h := by ext ⟨a, b⟩ ⟨c, e⟩; simp [revOp]
        let Φ : QState 3 (Fin 3) := fun s => Ψ (fun i => s i.rev)
        have hΦ : Φ ∈ GroundSpace1DOpenQ h 3 := by have := rev_mem_gs_b4 hΨ; rwa [hrr] at this
        have hcL0 : (fun p : Fin 3 × Fin 3 => ∑ c : Fin 3, z c * Φ ![p.1, p.2, c]) = 0 := by
          ext ⟨a, b⟩
          have h1 := congr_fun hcF0 (b, a)
          have hidx : ∀ c : Fin 3, (fun i : Fin 3 => (![a, b, c] : Fin 3 → Fin 3) i.rev) = ![c, b, a] := fun c => by
            funext k; fin_cases k <;> rfl
          simpa [Φ, hidx] using h1
        have hΦ0 : Φ = 0 := by by_contra hne; exact hz Φ hΦ hne hcL0
        ext s; have := congr_fun hΦ0 (fun i => s i.rev); simpa [Φ] using this
      have hff_rev := qutrit_dimK_four_g3_four_bijective_ff (revOp h)
        (by rw [finrank_opKerQ_revOp_b4, hdimK]) (by rw [finrank_gs_revOp_b4, hdim3])
        ((isFF1DOpenQ_revOp_iff h 6).mpr h6) z hbij_rev
      intro L; exact (isFF1DOpenQ_revOp_iff h L).mp (hff_rev L)
    · -- Left side has an injective `cFirst(z)` → `h` has bijective `algMulL 2 z`!
      push Not at hL
      rcases hL with ⟨z, hz⟩
      have hbij : Function.Bijective (algMulL (rowSpaceQ h) 2 z) :=
        algMulL2_bijective_of_cFirst_inj h hdimK hdim3 z fun Φ hΦ hcF0 => by
          by_contra hne; exact hz Φ hΦ hne hcF0
      exact qutrit_dimK_four_g3_four_bijective_ff h hdimK hdim3 h6 z hbij

/-- **Flagship Theorem (Unconditional Qutrit Rank `≥ 5` 1D Open Cutoff Upper Bound `= 6`)**:
    For EVERY two-qutrit interaction `h : TwoQuditOp 3` with `5 ≤ rank(h)`,
    `IsFF1DOpenQ h 6 → ∀ L, IsFF1DOpenQ h L`! -/
theorem qutrit_rank_ge_five_1d_open_cutoff_upper (h : TwoQuditOp 3)
    (hr : 5 ≤ Module.finrank ℂ (rowSpaceQ h)) (h6 : IsFF1DOpenQ h 6) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  by_cases hr6 : 6 ≤ Module.finrank ℂ (rowSpaceQ h)
  · exact qutrit_rank_ge_six_cutoff_upper h hr6 (isFF1DOpenQ_mono (by decide : 5 ≤ 6) h6)
  · have hdimK : Module.finrank ℂ (opKerQ h) = 4 := by
      have hsum := finrank_groundSpace1DOpenQ_two_add_rank h
      rw [finrank_groundSpace1DOpenQ_two_eq_opKerQ] at hsum
      omega
    exact qutrit_dimK_four_1d_open_cutoff_upper h hdimK h6

/-- **Exact Qutrit Rank-5 1D Open Cutoff `= 6`**:
    Combines the unconditional upper bound (`qutrit_rank_ge_five_1d_open_cutoff_upper`) with the
    explicit PSD lower-bound witness (`qutrit_rank_five_1d_open_lower_6`)! -/
theorem qutrit_rank_five_1d_open_cutoff_exact :
    (∀ h : TwoQuditOp 3, 5 ≤ Module.finrank ℂ (rowSpaceQ h) → IsFF1DOpenQ h 6 → ∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (rowSpaceQ h) = 5 ∧
      IsFF1DOpenQ h 5 ∧ ¬ IsFF1DOpenQ h 6) :=
  ⟨qutrit_rank_ge_five_1d_open_cutoff_upper, qutrit_rank_five_1d_open_lower_6⟩


end PU2
