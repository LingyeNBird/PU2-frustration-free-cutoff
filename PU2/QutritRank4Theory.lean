module

public import PU2.ReflectionAndSegre
public import PU2.UniversalDim3And2D

@[expose] public section


/-!
# PU2.QutritRank4Theory: Cross-Field Universal Theory for General Qutrits (`d = 3, r = 4`)

Establishes four Wave-5 cross-field universal theorems for general (non-reflection-symmetric)
qutrit (`d = 3`) interactions at the Segre boundary `r = 4` (`dim K = 5`) and arbitrary local
dimension `d` (zero `sorry`, zero `native_decide`, standard Lean axioms only):

1. **Theorem B1 — Universal Qutrit Singular-Relation Theorem (ALL ranks `r = 0..9`, NO PSD/symmetry)**:
   - `qutrit_singular_rowSpace_exists_prodState`: For EVERY `h : TwoQuditOp 3`, if every
     `3 × 3` matrix in `rowSpaceQ h` is singular (`det = 0`), then `∃ x ≠ 0, x ⊗ x ∈ opKerQ h`.
   - `qutrit_singular_rowSpace_ff_all_geometries`: Every singular-relation qutrit interaction is
     frustration-free across ALL FOUR geometries (`1D open`, `1D periodic`, `2D open`, `2D periodic`)
     for every lattice size.

2. **Theorem B2 (Segre Self-Projection), Theorem B3 (Interior Sub-Kernel Cascade), &
   Universal Surjective-Contraction Sub-Kernel Collapse (ALL `d ≥ 1`, ALL ranks)**:
   - `segre_self_proj_ff`: Any nonempty correspondence `S ⊆ ℙ(K) ∩ Σ` with `π₂(S) ⊆ π₁(S)` yields
     1D open product ground states for every `L`.
   - `subKernelPQ`: Interior `(p, q)` bond slice span `S_{p,q}(h) ≤ opKerQ h` of `G_{p+q+2}(h)`,
     with direct plug-in reductions to Wave 1 (`dim ≤ 2`, cutoff `4 + p + q`), Wave 3 (`dim ≤ 3`,
     cutoff `5 + p + q`), and Wave 3 (`d = 3, dim ≤ 4`, cutoff `6 + p + q`).
   - `finrank_sliceSpanR3_le_of_algMulR_inj` / `finrank_sliceSpanL3_le_of_algMulL_inj`:
     4-line universal theorem showing that injectivity of `algMulR 3 z` (or `algMulL 3 w`) forces
     `dim sliceSpanR3 h ≤ g_3(h)` (resp. `dim sliceSpanL3 h ≤ g_3(h)`), immediately closing
     `g_3(h) = 3` at cutoff `6` for ALL `d ≥ 1` and ALL ranks whenever either side has an injective
     contraction (`cutoff_1d_open_g3_three_of_inj`).

3. **Bridge B4 — Exact Koszul Degree-3 Duality & Finite-Dim Koszul Obstruction**:
   - `koszulDualOp h := opOfSubspace (rowSpaceQ h)` satisfies the exact degree-3 identity
     `finrank (GroundSpace1DOpenQ h 3) = 3 + finrank (GroundSpace1DOpenQ (koszulDualOp h) 3)`
     for every `d = 3, r = 4` (`dim K = 5`) interaction (`finrank_g3_eq_three_add_dual`).
   - `no_koszul_deg_le_three_r4` & `no_koszul_deg_four_r4`: Algebraic obstruction ruling out
     finite-dimensional Koszul `d = 3, r = 4` algebras of degree `≤ 4`.

4. **Theorem B-H2 — Exact General Qutrit Rank-4 `g_3 = 3` 1D Open Cutoff (`= 6`) & 8-nnz `{0,1}` Witness**:
   - `bounded_rank2_mat53_impossible`: No 3-dim space of `5 × 3` matrices of rank `≤ 2` without
     common right kernel has 5-dim column span (Atkinson–Lloyd `5 × 3` obstruction).
   - `so3_mul_subspace_dim_le_five_classify`: Every `3`-dim `V ≤ M_3(ℂ)` with no common left
     kernel and `dim(so₃ · V) ≤ 5` has a common right kernel (`row_span(V) ≤ 2`).
   - `qutrit_dimK_five_g3_three_1d_open_cutoff_upper`: For EVERY `h : TwoQuditOp 3` with
     `dim K = 5` and `dim G_3(h) = 3`, `IsFF1DOpenQ h 6 → ∀ L, IsFF1DOpenQ h L`.
   - `hQutritRank4G3Three`: Explicit 8-nonzero `{0, 1}` PSD interaction (`r_0 = |00⟩+|22⟩`,
     `r_1 = |01⟩`, `r_2 = |02⟩+|12⟩+|22⟩`, `r_3 = |11⟩+|20⟩`) with `rank = 4`, `g_3 = 3`,
     pure product state `ψ_5 ∈ G_5`, and `¬ IsFF1DOpenQ _ 6`, establishing
     `qutrit_rank_four_g3_three_1d_open_cutoff_exact`.

*(See `PU2/QutritRank4TheoryPart2.lean` for Theorem B-H1 `dim K = 5 ∧ 7 ≤ g_3 → period-2 product
state`, the combined reduction of all general `d = 3, r = 4` to `g_3 ∈ {4, 5, 6}`, and certified
`ℚ`/`ℂ` `L = 8` witness families `8B` and `8C`.)*
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder

/-! ### Part 1: Theorem B1 — Universal Qutrit Singular-Relation Theorem (ALL ranks `r = 0..9`) -/

section SingularRelations

/-- Convert a two-qutrit vector `M : TwoQudit 3` into a `3 × 3` complex matrix. -/
def toMat3 (M : TwoQudit 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun a b => M (a, b)

private lemma toMat3_add (M N : TwoQudit 3) : toMat3 (M + N) = toMat3 M + toMat3 N := by
  ext a b; rfl

private lemma toMat3_smul (c : ℂ) (M : TwoQudit 3) : toMat3 (c • M) = c • toMat3 M := by
  ext a b; rfl

/-- Helper: `tensorVecQ x x ∈ opKerQ h` iff `xᵀ (toMat3 M) x = 0` for all `M ∈ rowSpaceQ h`. -/
lemma tensorSelf_mem_opKerQ_iff_mat3 (h : TwoQuditOp 3) (x : Qudit 3) :
    tensorVecQ x x ∈ opKerQ h ↔ ∀ M ∈ rowSpaceQ h, x ⬝ᵥ (toMat3 M *ᵥ x) = 0 := by
  rw [mem_opKerQ_iff_forall_rowSpaceQ]
  refine forall₂_congr fun M _ => ?_
  have hcalc : M ⬝ᵥ tensorVecQ x x = x ⬝ᵥ (toMat3 M *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, toMat3, Matrix.of_apply, tensorVecQ,
      Fintype.sum_prod_type, Fin.sum_univ_three]
    ring
  rw [hcalc]

/-- Helper: if `V_w, U ≤ ℂ³` both have `dim ≥ 2` and `vᵀ M u = 0` for all `M ∈ rowSpaceQ h`,
    `v ∈ V_w`, `u ∈ U`, then `∃ x ≠ 0, tensorVecQ x x ∈ opKerQ h`. -/
private lemma exists_prodState_of_compression22 (h : TwoQuditOp 3)
    (V U : Submodule ℂ (Qudit 3)) (hV : 2 ≤ Module.finrank ℂ V) (hU : 2 ≤ Module.finrank ℂ U)
    (hkill : ∀ M ∈ rowSpaceQ h, ∀ v ∈ V, ∀ u ∈ U, v ⬝ᵥ (toMat3 M *ᵥ u) = 0) :
    ∃ x : Qudit 3, x ≠ 0 ∧ tensorVecQ x x ∈ opKerQ h := by
  have hinf_pos : 0 < Module.finrank ℂ ↥(V ⊓ U) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq V U
    have hle3 : Module.finrank ℂ ↥(V ⊔ U) ≤ 3 := (Submodule.finrank_le _).trans (by simp [Qudit])
    omega
  have hne : V ⊓ U ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hinf_pos; omega
  obtain ⟨x, ⟨hxV, hxU⟩, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨x, hx_ne, (tensorSelf_mem_opKerQ_iff_mat3 h x).mpr fun M hM => hkill M hM x hxV x hxU⟩

/-- Cross product on `ℂ³`. -/
private def cross3_r4 (x y : Qudit 3) : Qudit 3 :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

/-- Skew-symmetric `3 × 3` matrix representing `y ↦ x × y`. -/
def skewMat3_r4 (x : Qudit 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, -x 2, x 1], ![x 2, 0, -x 0], ![-x 1, x 0, 0]]

private lemma skewMat3_r4_mulVec (x y : Qudit 3) : skewMat3_r4 x *ᵥ y = cross3_r4 x y := by
  ext i; fin_cases i <;> simp [skewMat3_r4, cross3_r4, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private lemma skewMat3_r4_transpose (x : Qudit 3) : (skewMat3_r4 x)ᵀ = -skewMat3_r4 x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [skewMat3_r4]

private lemma skewMat3_r4_of_skew (S : Matrix (Fin 3) (Fin 3) ℂ) (hS : Sᵀ = -S) :
    S = skewMat3_r4 ![S 2 1, S 0 2, S 1 0] := by
  have hdiag : ∀ i : Fin 3, S i i = 0 := fun i => by
    have hi := congr_fun (congr_fun hS i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hi
    linear_combination hi / 2
  have h01 : S 0 1 = -S 1 0 := congr_fun (congr_fun hS 1) 0
  have h20 : S 2 0 = -S 0 2 := congr_fun (congr_fun hS 0) 2
  have h12 : S 1 2 = -S 2 1 := congr_fun (congr_fun hS 2) 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [skewMat3_r4, hdiag, h01, h20, h12]

private lemma skewMat3_r4_add (x y : Qudit 3) : skewMat3_r4 (x + y) = skewMat3_r4 x + skewMat3_r4 y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [skewMat3_r4] <;> ring

private lemma skewMat3_r4_smul (α : ℂ) (x : Qudit 3) : skewMat3_r4 (α • x) = α • skewMat3_r4 x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [skewMat3_r4]

private lemma finrank_so3_mulVec_r4 (w : Qudit 3) (hw : w ≠ 0) :
    Module.finrank ℂ (Submodule.span ℂ {u : Qudit 3 | ∃ x : Qudit 3, u = skewMat3_r4 x *ᵥ w}) = 2 := by
  let f : Qudit 3 →ₗ[ℂ] Qudit 3 :=
    { toFun := fun x => skewMat3_r4 x *ᵥ w
      map_add' := fun _ _ => by rw [skewMat3_r4_add, Matrix.add_mulVec]
      map_smul' := fun _ _ => by rw [skewMat3_r4_smul, Matrix.smul_mulVec]; rfl }
  have hspan : Submodule.span ℂ {u : Qudit 3 | ∃ x : Qudit 3, u = skewMat3_r4 x *ᵥ w} = LinearMap.range f := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩
    · rintro _ ⟨x, rfl⟩; exact Submodule.subset_span ⟨x, rfl⟩
  rw [hspan]
  have hker : LinearMap.ker f = Submodule.span ℂ ({w} : Set (Qudit 3)) := by
    ext x; simp only [LinearMap.mem_ker, f, LinearMap.coe_mk, AddHom.coe_mk, skewMat3_r4_mulVec,
      Submodule.mem_span_singleton]
    constructor
    · intro h0
      have e0 := congr_fun h0 0; have e1 := congr_fun h0 1; have e2 := congr_fun h0 2
      simp only [cross3_r4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply] at e0 e1 e2
      by_cases hw0 : w 0 ≠ 0
      · refine ⟨x 0 / w 0, ?_⟩; ext i; fin_cases i
        · simp; field_simp [hw0]
        · simp; field_simp [hw0]; linear_combination e2
        · simp; field_simp [hw0]; linear_combination -e1
      · push Not at hw0
        by_cases hw1 : w 1 ≠ 0
        · refine ⟨x 1 / w 1, ?_⟩; ext i; fin_cases i
          · simp [hw0]; rw [hw0, mul_zero, sub_zero] at e2
            exact ((mul_eq_zero.mp e2).resolve_right hw1).symm
          · simp; field_simp [hw1]
          · simp; field_simp [hw1]; linear_combination e0
        · push Not at hw1
          have hw2 : w 2 ≠ 0 := fun h => hw (by ext i; fin_cases i; exact hw0; exact hw1; exact h)
          refine ⟨x 2 / w 2, ?_⟩; ext i; fin_cases i
          · simp [hw0]; rw [hw0, mul_zero, zero_sub, neg_eq_zero] at e1
            exact ((mul_eq_zero.mp e1).resolve_right hw2).symm
          · simp [hw1]; rw [hw1, mul_zero, sub_zero] at e0
            exact ((mul_eq_zero.mp e0).resolve_right hw2).symm
          · simp; field_simp [hw2]
    · rintro ⟨α, rfl⟩; ext i; fin_cases i <;> simp [cross3_r4] <;> ring
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hker, finrank_span_singleton hw] at hrn
  have h3 : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
  omega

/-- Elementary helper: if three linear functionals `f, g, k : V →ₗ[ℂ] ℂ` satisfy
    `∀ z, f z * g z * k z = 0`, then `f = 0 ∨ g = 0 ∨ k = 0`. -/
private lemma linear_triple_prod_zero_r4 {V : Type*} [AddCommGroup V] [Module ℂ V]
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
      have hbad : ∀ t : ℂ, f (z₀ + t • z) ≠ 0 → g (z₀ + t • z) ≠ 0 → t ≠ 0 → k z = 0 := by
        intro t hft hgt ht
        have h1 := (mul_eq_zero.mp (h (z₀ + t • z))).resolve_left (mul_ne_zero hft hgt)
        rw [map_add, map_smul, smul_eq_mul, hk0, zero_add] at h1
        exact (mul_eq_zero.mp h1).resolve_left ht
      have huniq : ∀ (φ : V →ₗ[ℂ] ℂ), φ z₀ ≠ 0 → ∀ t₁ t₂ : ℂ, t₁ ≠ t₂ →
          φ (z₀ + t₁ • z) = 0 → φ (z₀ + t₂ • z) = 0 → False := fun φ hφ0 t₁ t₂ hne h1 h2 => by
        rw [map_add, map_smul, smul_eq_mul] at h1 h2
        have hdiff : (t₁ - t₂) * φ z = 0 := by linear_combination h1 - h2
        have hφz : φ z = 0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
        rw [hφz, mul_zero, add_zero] at h1; exact hφ0 h1
      by_contra hkz
      have hor : ∀ t : ℂ, t ≠ 0 → f (z₀ + t • z) = 0 ∨ g (z₀ + t • z) = 0 := fun t ht => by
        by_contra hboth; push Not at hboth; exact hkz (hbad t hboth.1 hboth.2 ht)
      rcases hor 1 (by norm_num) with hf1 | hg1
      · rcases hor 2 (by norm_num) with hf2 | hg2
        · exact huniq f hf0 1 2 (by norm_num) hf1 hf2
        · rcases hor 3 (by norm_num) with hf3 | hg3
          · exact huniq f hf0 1 3 (by norm_num) hf1 hf3
          · exact huniq g hg0 2 3 (by norm_num) hg2 hg3
      · rcases hor 2 (by norm_num) with hf2 | hg2
        · rcases hor 3 (by norm_num) with hf3 | hg3
          · exact huniq f hf0 2 3 (by norm_num) hf2 hf3
          · exact huniq g hg0 1 3 (by norm_num) hg1 hg3
        · exact huniq g hg0 1 2 (by norm_num) hg1 hg2

/-- Helper: if a subspace `W ≤ M₃(ℂ)` of singular matrices has `4 ≤ finrank W` and no common left
    or right kernel, then `W` is a `(2, 2)`-compression space (`∃ V U` of dim `2` with
    `∀ M ∈ W, ∀ v ∈ V, ∀ u ∈ U, vᵀ M u = 0`). -/
private lemma singular_mat3_dim_ge_four_compression
    (W : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ))
    (hdim4 : 4 ≤ Module.finrank ℂ W)
    (hdet : ∀ M ∈ W, M.det = 0)
    (hno_right : ∀ v : Qudit 3, (∀ M ∈ W, M *ᵥ v = 0) → v = 0)
    (hno_left : ∀ u : Qudit 3, (∀ M ∈ W, Mᵀ *ᵥ u = 0) → u = 0) :
    ∃ V U : Submodule ℂ (Qudit 3), Module.finrank ℂ V = 2 ∧ Module.finrank ℂ U = 2 ∧
      ∀ M ∈ W, ∀ v ∈ V, ∀ u ∈ U, v ⬝ᵥ (M *ᵥ u) = 0 := by
  classical
  -- Step 1: Must exist `M₀ ∈ W` of rank `2` (if all `M ∈ W` have rank ≤ 1, we get a common left or right kernel!).
  have hex_rk2 : ∃ M₀ ∈ W, Module.finrank ℂ (LinearMap.range M₀.mulVecLin) = 2 := by
    by_contra hall; push Not at hall
    have hrk1 : ∀ M ∈ W, Module.finrank ℂ (LinearMap.range M.mulVecLin) ≤ 1 := fun M hM => by
      have hle2 : Module.finrank ℂ (LinearMap.range M.mulVecLin) ≤ 2 := by
        by_contra h3; push Not at h3
        have hrg3 : Module.finrank ℂ (LinearMap.range M.mulVecLin) = 3 := by
          have hle3 : Module.finrank ℂ (LinearMap.range M.mulVecLin) ≤ 3 :=
            (Submodule.finrank_le (LinearMap.range M.mulVecLin)).trans (by simp)
          omega
        have hinj : Function.Injective M.mulVecLin := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
          rw [hrg3] at hrn
          have h3 : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
          rw [h3] at hrn
          have hbot : LinearMap.ker M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
          intro v hv; exact (Submodule.mem_bot ℂ).mp (hbot ▸ hv)
        obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hdet M hM)
        exact hv_ne (hinj (by simpa using hv0))
      have hne2 := hall M hM; omega
    -- Pick nonzero `M₀ ∈ W`, say `M₀ = a₀ ⊗ b₀`. Every `M ∈ W` must share row `b₀` or col `a₀`!
    have hW_ne : W ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hdim4; omega
    obtain ⟨M₀, hM₀, hM₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    have hex_v0 : ∃ v₀ : Qudit 3, M₀ *ᵥ v₀ ≠ 0 := by
      by_contra h0; push Not at h0; apply hM₀_ne; ext i j
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congr_fun (h0 (Pi.single j 1)) i
    rcases hex_v0 with ⟨v₀, hv₀⟩
    let a₀ : Qudit 3 := M₀ *ᵥ v₀
    let K₀ : Submodule ℂ (Qudit 3) := LinearMap.ker M₀.mulVecLin
    have hdim_r0 : Module.finrank ℂ (LinearMap.range M₀.mulVecLin) = 1 := by
      have hpos : 0 < Module.finrank ℂ (LinearMap.range M₀.mulVecLin) := by
        rw [Module.finrank_pos_iff]; exact ⟨⟨⟨a₀, v₀, rfl⟩, 0, fun e => hv₀ (congr_arg Subtype.val e)⟩⟩
      have := hrk1 M₀ hM₀; omega
    have hdimK0 : Module.finrank ℂ K₀ = 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker M₀.mulVecLin
      have h3 : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
      rw [hdim_r0, h3] at hrn
      change Module.finrank ℂ (LinearMap.ker M₀.mulVecLin) = 2; omega
    -- For every `M ∈ W`, either `range M ≤ span {a₀}` OR `K₀ ≤ ker M`!
    have hdich : ∀ M ∈ W, (LinearMap.range M.mulVecLin ≤ Submodule.span ℂ ({a₀} : Set _)) ∨
        (K₀ ≤ LinearMap.ker M.mulVecLin) := by
      intro M hM
      by_cases hle : LinearMap.range M.mulVecLin ≤ Submodule.span ℂ ({a₀} : Set _)
      · exact Or.inl hle
      · right; intro u hu; rw [LinearMap.mem_ker]; by_contra hMu
        have hspan_of_rk1 : ∀ (N : Matrix (Fin 3) (Fin 3) ℂ), N ∈ W → ∀ x y : Qudit 3, N *ᵥ x ≠ 0 →
            N *ᵥ y ∈ Submodule.span ℂ ({N *ᵥ x} : Set _) := fun N hN x y hx => by
          have hsub : Submodule.span ℂ ({N *ᵥ x} : Set _) ≤ LinearMap.range N.mulVecLin := by
            rw [Submodule.span_le]; rintro _ rfl; exact ⟨x, rfl⟩
          have heq := Submodule.eq_of_le_of_finrank_le hsub (by rw [finrank_span_singleton hx]; exact hrk1 N hN)
          rw [heq]; exact ⟨y, rfl⟩
        have hnot_mem : M *ᵥ u ∉ Submodule.span ℂ ({a₀} : Set _) := by
          intro hm; apply hle; rintro _ ⟨x, rfl⟩
          have h1 := hspan_of_rk1 M hM u x hMu
          rw [Submodule.mem_span_singleton] at h1; rcases h1 with ⟨c, hc⟩
          change M *ᵥ x ∈ Submodule.span ℂ ({a₀} : Set _)
          rw [← hc]; exact Submodule.smul_mem _ _ hm
        have hsum_u : (M₀ + M) *ᵥ u = M *ᵥ u := by
          rw [Matrix.add_mulVec]; have hu0 : M₀ *ᵥ u = 0 := hu; rw [hu0, zero_add]
        have h1 := hspan_of_rk1 M hM u v₀ hMu
        have h2 := hspan_of_rk1 (M₀ + M) (W.add_mem hM₀ hM) u v₀ (by rw [hsum_u]; exact hMu)
        rw [hsum_u] at h2
        have ha0_in : a₀ ∈ Submodule.span ℂ ({M *ᵥ u} : Set _) := by
          have heq : a₀ = (M₀ + M) *ᵥ v₀ - M *ᵥ v₀ := by rw [Matrix.add_mulVec]; simp [a₀]
          rw [heq]; exact Submodule.sub_mem _ h2 h1
        rw [Submodule.mem_span_singleton] at ha0_in; rcases ha0_in with ⟨c, hc⟩
        have hc0 : c ≠ 0 := fun h0 => hv₀ (by change a₀ = 0; rw [← hc, h0, zero_smul])
        exact hnot_mem (Submodule.mem_span_singleton.mpr ⟨c⁻¹, by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩)
    -- Two submodules cannot cover `W` unless one equals `W`!
    let W1 : Submodule ℂ W :=
      { carrier := {M | LinearMap.range M.val.mulVecLin ≤ Submodule.span ℂ ({a₀} : Set _)}
        add_mem' := fun {M₁ M₂} h1 h2 => by
          rintro _ ⟨x, rfl⟩
          simp only [Submodule.coe_add, Matrix.mulVecLin_apply, Matrix.add_mulVec]
          exact Submodule.add_mem _ (h1 ⟨x, rfl⟩) (h2 ⟨x, rfl⟩)
        zero_mem' := by rintro _ ⟨x, rfl⟩; simp
        smul_mem' := fun c {M} hM => by
          rintro _ ⟨x, rfl⟩
          simp only [SetLike.val_smul, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
          exact Submodule.smul_mem _ _ (hM ⟨x, rfl⟩) }
    let W2 : Submodule ℂ W :=
      { carrier := {M | K₀ ≤ LinearMap.ker M.val.mulVecLin}
        add_mem' := fun {M₁ M₂} h1 h2 u hu => by
          rw [LinearMap.mem_ker]
          simp only [Submodule.coe_add, Matrix.mulVecLin_apply, Matrix.add_mulVec]
          have e1 : M₁.val *ᵥ u = 0 := h1 hu; have e2 : M₂.val *ᵥ u = 0 := h2 hu; rw [e1, e2, add_zero]
        zero_mem' := fun _ _ => by simp
        smul_mem' := fun c {M} hM u hu => by
          rw [LinearMap.mem_ker]
          simp only [SetLike.val_smul, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
          have e1 : M.val *ᵥ u = 0 := hM hu; rw [e1, smul_zero] }
    have hcov : ∀ M : W, M ∈ W1 ∨ M ∈ W2 := fun M => hdich M.val M.2
    have hor : W1 = ⊤ ∨ W2 = ⊤ := by
      by_contra hneither; push Not at hneither
      obtain ⟨x, hx⟩ : ∃ x : W, x ∉ W1 := by
        by_contra h; push Not at h; exact hneither.1 (eq_top_iff.mpr fun m _ => h m)
      obtain ⟨y, hy⟩ : ∃ y : W, y ∉ W2 := by
        by_contra h; push Not at h; exact hneither.2 (eq_top_iff.mpr fun m _ => h m)
      have hx2 : x ∈ W2 := (hcov x).resolve_left hx
      have hy1 : y ∈ W1 := (hcov y).resolve_right hy
      rcases hcov (x + y) with hxy1 | hxy2
      · exact hx (by simpa using W1.sub_mem hxy1 hy1)
      · exact hy (by simpa using W2.sub_mem hxy2 hx2)
    rcases hor with hW1 | hW2
    · -- Every `M ∈ W` has `range M ≤ span {a₀}` → `a₀^⊥` (dim 2!) is a common left kernel!
      let evA : Qudit 3 →ₗ[ℂ] ℂ :=
        { toFun := fun u => u ⬝ᵥ a₀, map_add' := fun _ _ => add_dotProduct _ _ _,
          map_smul' := fun _ _ => smul_dotProduct _ _ _ }
      have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker evA) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker evA
        have hle1 : Module.finrank ℂ (LinearMap.range evA) ≤ 1 := (Submodule.finrank_le _).trans (by simp)
        simp at hrn; omega
      rw [Module.finrank_pos_iff] at hker_pos
      obtain ⟨⟨u, hu⟩, hu_ne⟩ := exists_ne (0 : LinearMap.ker evA)
      apply hu_ne; apply Subtype.ext; apply hno_left u; intro M hM
      ext j
      have hcol : M *ᵥ Pi.single j 1 ∈ Submodule.span ℂ ({a₀} : Set _) :=
        (eq_top_iff.mp hW1 (Submodule.mem_top : (⟨M, hM⟩ : W) ∈ ⊤)) ⟨Pi.single j 1, rfl⟩
      rw [Submodule.mem_span_singleton] at hcol; rcases hcol with ⟨c, hc⟩
      have hdot : (Mᵀ *ᵥ u) j = u ⬝ᵥ (M *ᵥ Pi.single j 1) := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply]; ring
      rw [hdot, ← hc, dotProduct_smul, show u ⬝ᵥ a₀ = 0 from hu, smul_zero]; rfl
    · -- Every `M ∈ W` kills `K₀` (`dim K₀ = 2`) → common right kernel!
      have hK0_ne : K₀ ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hdimK0; omega
      obtain ⟨v, hvK, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0_ne
      exact hv_ne (hno_right v fun M hM => (eq_top_iff.mp hW2 (Submodule.mem_top : (⟨M, hM⟩ : W) ∈ ⊤)) hvK)
  -- Step 2: Normalize `M₀` of rank 2 via invertible `P, Q ∈ M₃(ℂ)` so `P * M₀ * Q = E₀₀ + E₁₁`!
  rcases hex_rk2 with ⟨M₀, hM₀, hM₀_rk2⟩
  let K0 : Submodule ℂ (Qudit 3) := LinearMap.ker M₀.mulVecLin
  have hdimK0 : Module.finrank ℂ K0 = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker M₀.mulVecLin
    have h3 : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
    rw [hM₀_rk2, h3] at hrn
    change Module.finrank ℂ (LinearMap.ker M₀.mulVecLin) = 1; omega
  obtain ⟨C0, hC0⟩ := Submodule.exists_isCompl K0
  have hdimC0 : Module.finrank ℂ C0 = 2 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hC0; simp at hsum; omega
  let bC0 : Module.Basis (Fin 2) ℂ C0 := Module.finBasisOfFinrankEq ℂ C0 hdimC0
  let bK0 : Module.Basis (Fin 1) ℂ K0 := Module.finBasisOfFinrankEq ℂ K0 hdimK0
  let qVec : Fin 3 → Qudit 3 := ![(bC0 0).val, (bC0 1).val, (bK0 0).val]
  let Qmat : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => qVec j i
  have hq_li : LinearIndependent ℂ qVec := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_three] at hg
    have hmemC : g 0 • (bC0 0).val + g 1 • (bC0 1).val ∈ C0 := C0.add_mem (C0.smul_mem _ (bC0 0).2) (C0.smul_mem _ (bC0 1).2)
    have hmemK : g 2 • (bK0 0).val ∈ K0 := K0.smul_mem _ (bK0 0).2
    have hzeroK : g 2 • (bK0 0).val = 0 := by
      have hin : g 2 • (bK0 0).val ∈ K0 ⊓ C0 := ⟨hmemK, (eq_neg_of_add_eq_zero_right (by simpa [qVec] using hg)) ▸ C0.neg_mem hmemC⟩
      rwa [hC0.inf_eq_bot, Submodule.mem_bot] at hin
    have hzeroK' : g 2 • bK0 0 = 0 := Subtype.ext hzeroK
    have hg2 : g 2 = 0 := Fintype.linearIndependent_iff.mp bK0.linearIndependent (fun _ => g 2) (by simpa using hzeroK') 0
    have hzeroC : g 0 • bC0 0 + g 1 • bC0 1 = 0 := Subtype.ext (by
      have h1 : g 0 • (bC0 0).val + g 1 • (bC0 1).val + g 2 • (bK0 0).val = 0 := by simpa [qVec] using hg
      rwa [hg2, zero_smul, add_zero] at h1)
    have hg01 := Fintype.linearIndependent_iff.mp bC0.linearIndependent ![g 0, g 1] (by rw [Fin.sum_univ_two]; exact hzeroC)
    intro i; fin_cases i; exact hg01 0; exact hg01 1; exact hg2
  have hQ_unit : IsUnit Qmat.det := by
    rw [isUnit_iff_ne_zero]; intro hd0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0
    have hsum : ∑ j : Fin 3, v j • qVec j = 0 := by
      ext i; have hi := congr_fun hv0 i
      simp only [Qmat, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hi]; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    exact hv_ne (funext (Fintype.linearIndependent_iff.mp hq_li v hsum))
  let p0 : Qudit 3 := M₀ *ᵥ qVec 0
  let p1 : Qudit 3 := M₀ *ᵥ qVec 1
  have hp01_li : LinearIndependent ℂ ![p0, p1] := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
    have hker : g 0 • (bC0 0).val + g 1 • (bC0 1).val ∈ K0 := by
      change M₀ *ᵥ (g 0 • (bC0 0).val + g 1 • (bC0 1).val) = 0
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; exact hg
    have hmemC : g 0 • (bC0 0).val + g 1 • (bC0 1).val ∈ C0 := C0.add_mem (C0.smul_mem _ (bC0 0).2) (C0.smul_mem _ (bC0 1).2)
    have hzero : g 0 • bC0 0 + g 1 • bC0 1 = 0 := Subtype.ext (by
      have hin : g 0 • (bC0 0).val + g 1 • (bC0 1).val ∈ K0 ⊓ C0 := ⟨hker, hmemC⟩
      rwa [hC0.inf_eq_bot, Submodule.mem_bot] at hin)
    exact Fintype.linearIndependent_iff.mp bC0.linearIndependent g (by rw [Fin.sum_univ_two]; exact hzero)
  let R0 : Submodule ℂ (Qudit 3) := Submodule.span ℂ (Set.range ![p0, p1])
  have hdimR0 : Module.finrank ℂ R0 = 2 := by rw [finrank_span_eq_card hp01_li, Fintype.card_fin]
  obtain ⟨D0, hD0⟩ := Submodule.exists_isCompl R0
  have hdimD0 : Module.finrank ℂ D0 = 1 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hD0; simp at hsum; omega
  let bD0 : Module.Basis (Fin 1) ℂ D0 := Module.finBasisOfFinrankEq ℂ D0 hdimD0
  let pVec : Fin 3 → Qudit 3 := ![p0, p1, (bD0 0).val]
  let Pinv : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => pVec j i
  have hp_li : LinearIndependent ℂ pVec := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_three] at hg
    have hmemR : g 0 • p0 + g 1 • p1 ∈ R0 := R0.add_mem (R0.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩)) (R0.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))
    have hmemD : g 2 • (bD0 0).val ∈ D0 := D0.smul_mem _ (bD0 0).2
    have hzD : g 2 • (bD0 0).val = 0 := by
      have hin : g 2 • (bD0 0).val ∈ R0 ⊓ D0 := ⟨(eq_neg_of_add_eq_zero_right (by simpa [pVec] using hg)) ▸ R0.neg_mem hmemR, hmemD⟩
      rwa [hD0.inf_eq_bot, Submodule.mem_bot] at hin
    have hzD' : g 2 • bD0 0 = 0 := Subtype.ext hzD
    have hg2 : g 2 = 0 := Fintype.linearIndependent_iff.mp bD0.linearIndependent (fun _ => g 2) (by simpa using hzD') 0
    have hzR : g 0 • p0 + g 1 • p1 = 0 := by
      have h1 : g 0 • p0 + g 1 • p1 + g 2 • (bD0 0).val = 0 := by simpa [pVec] using hg
      rwa [hg2, zero_smul, add_zero] at h1
    have hg01 := Fintype.linearIndependent_iff.mp hp01_li ![g 0, g 1] (by rw [Fin.sum_univ_two]; exact hzR)
    intro i; fin_cases i; exact hg01 0; exact hg01 1; exact hg2
  have hPinv_unit : IsUnit Pinv.det := by
    rw [isUnit_iff_ne_zero]; intro hd0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0
    have hsum : ∑ j : Fin 3, v j • pVec j = 0 := by
      ext i; have hi := congr_fun hv0 i
      simp only [Pinv, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hi]; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    exact hv_ne (funext (Fintype.linearIndependent_iff.mp hp_li v hsum))
  let Pmat : Matrix (Fin 3) (Fin 3) ℂ := Pinv⁻¹
  have hPmat_unit : IsUnit Pmat.det := by
    rw [Matrix.det_nonsing_inv]; exact hPinv_unit.ringInverse
  let conjEquiv : Matrix (Fin 3) (Fin 3) ℂ ≃ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
    { toFun := fun M => Pmat * M * Qmat
      invFun := fun N => Pinv * N * Qmat⁻¹
      left_inv := fun M => by
        simp [Pmat, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ_unit]
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPinv_unit, Matrix.one_mul]
      right_inv := fun N => by
        simp [Pmat, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQ_unit]
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPinv_unit, Matrix.one_mul]
      map_add' := fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ => by simp }
  let W' : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) := W.map conjEquiv.toLinearMap
  have hW'_dim4 : 4 ≤ Module.finrank ℂ W' := by rw [LinearEquiv.finrank_map_eq]; exact hdim4
  have hW'_det : ∀ N ∈ W', N.det = 0 := by
    rintro _ ⟨M, hM, rfl⟩; simp [conjEquiv, Matrix.det_mul, hdet M hM]
  have hW'_no_right : ∀ v : Qudit 3, (∀ N ∈ W', N *ᵥ v = 0) → v = 0 := fun v hv => by
    have hQv : Qmat *ᵥ v = 0 := hno_right (Qmat *ᵥ v) fun M hM => by
      have h1 := congr_arg (Pinv *ᵥ ·) (hv (conjEquiv M) ⟨M, hM, rfl⟩)
      simp only [conjEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Pmat,
        Matrix.mulVec_zero, Matrix.mulVec_mulVec] at h1
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPinv_unit,
        Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1; exact h1
    have h2 := congr_arg (Qmat⁻¹ *ᵥ ·) hQv
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQ_unit] using h2
  have hW'_no_left : ∀ u : Qudit 3, (∀ N ∈ W', Nᵀ *ᵥ u = 0) → u = 0 := fun u hu => by
    have hPu : Pmatᵀ *ᵥ u = 0 := hno_left (Pmatᵀ *ᵥ u) fun M hM => by
      have h1 := congr_arg (Qmat⁻¹ᵀ *ᵥ ·) (hu (conjEquiv M) ⟨M, hM, rfl⟩)
      simp only [conjEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.transpose_mul, Matrix.mulVec_zero, Matrix.mulVec_mulVec] at h1
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
        Matrix.mul_nonsing_inv _ hQ_unit, Matrix.transpose_one, Matrix.one_mul,
        ← Matrix.mulVec_mulVec] at h1; exact h1
    have h2 := congr_arg (Pinvᵀ *ᵥ ·) hPu
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul] at h2
    change (Pinv⁻¹ * Pinv)ᵀ *ᵥ u = Pinvᵀ *ᵥ 0 at h2
    rw [Matrix.nonsing_inv_mul _ hPinv_unit, Matrix.transpose_one, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
    exact h2
  let E01 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]]
  have hE01_mem : E01 ∈ W' := by
    refine ⟨M₀, hM₀, ?_⟩
    have hmul : Pinv * E01 = M₀ * Qmat := by
      ext i j
      have hcol : (M₀ * Qmat) i j = (M₀ *ᵥ qVec j) i := by
        simp [Qmat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hcol]; fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_three, Pinv, pVec, p0, E01]
      · simp [Matrix.mul_apply, Fin.sum_univ_three, Pinv, pVec, p1, E01]
      · have h0 : M₀ *ᵥ qVec 2 = 0 := (bK0 0).2
        simp [Matrix.mul_apply, Fin.sum_univ_three, h0, E01]
    have h1 := congr_arg (Pmat * ·) hmul
    simp only [Pmat, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPinv_unit, Matrix.one_mul] at h1
    exact h1.symm
  -- Step 3: For every `N ∈ W'`, `det(t • E01 + N) = 0` ⇒ `N 2 2 = 0` and `N 0 2 * N 2 0 + N 1 2 * N 2 1 = 0`!
  have hW'_22_quad : ∀ N ∈ W', N 2 2 = 0 ∧ N 0 2 * N 2 0 + N 1 2 * N 2 1 = 0 := fun N hN => by
    have hpoly : ∀ t : ℂ, (t • E01 + N).det = 0 := fun t => hW'_det _ (W'.add_mem (W'.smul_mem t hE01_mem) hN)
    have h0 := hpoly 0; have h1 := hpoly 1; have hm1 := hpoly (-1)
    rw [Matrix.det_fin_three] at h0 h1 hm1
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, E01, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_mul, one_mul, neg_mul, zero_add] at h0 h1 hm1
    have h22 : N 2 2 = 0 := by linear_combination (h1 + hm1 - 2 * h0) / 2
    have hq : N 0 2 * N 2 0 + N 1 2 * N 2 1 = 0 := by
      rw [h22] at h1 hm1; linear_combination -(h1 - hm1) / 2
    exact ⟨h22, hq⟩
  -- Polarize `C₂(N) · R₂(N) = 0`: `C₂(N) · R₂(N') + C₂(N') · R₂(N) = 0`!
  have hpol : ∀ N ∈ W', ∀ N' ∈ W',
      (N 0 2 * N' 2 0 + N 1 2 * N' 2 1) + (N' 0 2 * N 2 0 + N' 1 2 * N 2 1) = 0 := fun N hN N' hN' => by
    have h1 := (hW'_22_quad N hN).2
    have h2 := (hW'_22_quad N' hN').2
    have h3 := (hW'_22_quad (N + N') (W'.add_mem hN hN')).2
    simp only [Matrix.add_apply] at h3
    linear_combination h3 - h1 - h2
  -- Define `C2 : W' →ₗ (Fin 2 → ℂ)` (`N ↦ ![N 0 2, N 1 2]`) and `R2 : W' →ₗ (Fin 2 → ℂ)` (`N ↦ ![N 2 0, N 2 1]`)!
  let C2 : W' →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun N => ![N.val 0 2, N.val 1 2]
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl }
  let R2 : W' →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun N => ![N.val 2 0, N.val 2 1]
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl }
  -- Neither `C2` nor `R2` can be identically zero (else `e₂` is a common right/left kernel of `W'`!).
  have hC2_ne : LinearMap.range C2 ≠ ⊥ := by
    intro hbot
    have he2 : (Pi.single 2 1 : Qudit 3) = 0 := hW'_no_right (Pi.single 2 1) fun N hN => by
      have h0 : C2 ⟨N, hN⟩ = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ ⟨⟨N, hN⟩, rfl⟩)
      ext i; fin_cases i
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, C2] using congr_fun h0 0
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, C2] using congr_fun h0 1
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using (hW'_22_quad N hN).1
    have := congr_fun he2 2; simp at this
  have hR2_ne : LinearMap.range R2 ≠ ⊥ := by
    intro hbot
    have he2 : (Pi.single 2 1 : Qudit 3) = 0 := hW'_no_left (Pi.single 2 1) fun N hN => by
      have h0 : R2 ⟨N, hN⟩ = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ ⟨⟨N, hN⟩, rfl⟩)
      ext i; fin_cases i
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, R2] using congr_fun h0 0
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, R2] using congr_fun h0 1
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using (hW'_22_quad N hN).1
    have := congr_fun he2 2; simp at this
  -- Case split on `dim range C2` (`1` or `2`):
  -- First show `dim range C2 = 2` is IMPOSSIBLE because it forces `dim W' ≤ 3`!
  have hC2_dim1 : Module.finrank ℂ (LinearMap.range C2) = 1 := by
    have hpos : 0 < Module.finrank ℂ (LinearMap.range C2) := by
      rw [Module.finrank_pos_iff]; obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC2_ne
      exact ⟨⟨⟨x, hx⟩, 0, fun e => hx0 (congr_arg Subtype.val e)⟩⟩
    have hle2 : Module.finrank ℂ (LinearMap.range C2) ≤ 2 := (Submodule.finrank_le _).trans (by simp)
    by_contra hne1
    have hC2_top : LinearMap.range C2 = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        have h2 : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by simp
        rw [h2]; omega)
    -- Pick `N1, N2 ∈ W'` with `C2 N1 = ![1, 0]` and `C2 N2 = ![0, 1]`!
    obtain ⟨⟨N1, hN1⟩, hC1⟩ := (eq_top_iff.mp hC2_top) (Submodule.mem_top : (![1, 0] : Fin 2 → ℂ) ∈ ⊤)
    obtain ⟨⟨N2, hN2⟩, hC2⟩ := (eq_top_iff.mp hC2_top) (Submodule.mem_top : (![0, 1] : Fin 2 → ℂ) ∈ ⊤)
    have hN1_c : N1 0 2 = 1 ∧ N1 1 2 = 0 := ⟨congr_fun hC1 0, congr_fun hC1 1⟩
    have hN2_c : N2 0 2 = 0 ∧ N2 1 2 = 1 := ⟨congr_fun hC2 0, congr_fun hC2 1⟩
    -- From `hW'_22_quad` & `hpol`: `N1 2 0 = 0`, `N2 2 1 = 0`, `N1 2 1 + N2 2 0 = 0`!
    have hN1_20 : N1 2 0 = 0 := by have := (hW'_22_quad N1 hN1).2; rw [hN1_c.1, hN1_c.2] at this; linear_combination this
    have hN2_21 : N2 2 1 = 0 := by have := (hW'_22_quad N2 hN2).2; rw [hN2_c.1, hN2_c.2] at this; linear_combination this
    let α : ℂ := N1 2 1
    have hN2_20 : N2 2 0 = -α := by
      have := hpol N1 hN1 N2 hN2; rw [hN1_c.1, hN1_c.2, hN2_c.1, hN2_c.2, hN1_20, hN2_21] at this
      dsimp only [α]; linear_combination this
    -- For EVERY `N ∈ W'`, `N 2 0 = -α * N 1 2` and `N 2 1 = α * N 0 2`!
    have hR2_eq : ∀ N ∈ W', N 2 0 = -α * N 1 2 ∧ N 2 1 = α * N 0 2 := fun N hN => by
      have p1 := hpol N hN N1 hN1; rw [hN1_c.1, hN1_c.2, hN1_20] at p1
      have p2 := hpol N hN N2 hN2; rw [hN2_c.1, hN2_c.2, hN2_21, hN2_20] at p2
      exact ⟨by dsimp only [α] at p1 ⊢; linear_combination p1, by dsimp only [α] at p2 ⊢; linear_combination p2⟩
    have hα_ne : α ≠ 0 := by
      intro hα0; apply hR2_ne; rw [eq_bot_iff]; rintro _ ⟨⟨N, hN⟩, rfl⟩
      rw [Submodule.mem_bot]; ext i; fin_cases i
      · simpa [R2, hα0] using (hR2_eq N hN).1
      · simpa [R2, hα0] using (hR2_eq N hN).2
    -- Every `N ∈ ker C2` has `N 0 2 = N 1 2 = N 2 0 = N 2 1 = N 2 2 = 0`; substituting `N + s • N'` into `det = 0`
    -- forces `N 0 1 = 0, N 1 0 = 0, N 1 1 = N 0 0` → `N = N 0 0 • E01`, so `dim ker C2 ≤ 1` and `dim W' ≤ 3`!
    have hker_le1 : LinearMap.ker C2 ≤ Submodule.span ℂ ({(⟨E01, hE01_mem⟩ : W')} : Set W') := by
      rintro ⟨N, hN⟩ hNker
      have h02 : N 0 2 = 0 := congr_fun hNker 0
      have h12 : N 1 2 = 0 := congr_fun hNker 1
      have h20 : N 2 0 = 0 := by simpa [h12] using (hR2_eq N hN).1
      have h21 : N 2 1 = 0 := by simpa [h02] using (hR2_eq N hN).2
      have h22 : N 2 2 = 0 := (hW'_22_quad N hN).1
      have hcoeff : ∀ N' ∈ W',
          -N 0 1 * (N' 1 2) ^ 2 + (N 1 1 - N 0 0) * N' 0 2 * N' 1 2 + N 1 0 * (N' 0 2) ^ 2 = 0 := fun N' hN' => by
        have h1 := hW'_det (N + N') (W'.add_mem hN hN')
        have hm1 := hW'_det (N + (-1 : ℂ) • N') (W'.add_mem hN (W'.smul_mem (-1) hN'))
        have hN'_20 := (hR2_eq N' hN').1
        have hN'_21 := (hR2_eq N' hN').2
        have hN'_22 := (hW'_22_quad N' hN').1
        rw [Matrix.det_fin_three] at h1 hm1
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h02, h12, h20, h21, h22,
          hN'_20, hN'_21, hN'_22, zero_add, add_zero, neg_mul, one_mul, mul_zero] at h1 hm1
        have hsum : α * (-N 0 1 * (N' 1 2) ^ 2 + (N 1 1 - N 0 0) * N' 0 2 * N' 1 2 + N 1 0 * (N' 0 2) ^ 2) = 0 := by
          linear_combination (h1 + hm1) / 2
        exact (mul_eq_zero.mp hsum).resolve_left hα_ne
      have h10 : N 1 0 = 0 := by
        have := hcoeff N1 hN1; rw [hN1_c.1, hN1_c.2] at this; linear_combination this
      have h01 : N 0 1 = 0 := by
        have := hcoeff N2 hN2; rw [hN2_c.1, hN2_c.2] at this; linear_combination -this
      have h11 : N 1 1 = N 0 0 := by
        have := hcoeff (N1 + N2) (W'.add_mem hN1 hN2)
        simp only [Matrix.add_apply, hN1_c.1, hN1_c.2, hN2_c.1, hN2_c.2, h10, h01] at this
        linear_combination this
      rw [Submodule.mem_span_singleton]; refine ⟨N 0 0, Subtype.ext ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [E01, h01, h02, h10, h11, h12, h20, h21, h22]
    have hE01_ne : (⟨E01, hE01_mem⟩ : W') ≠ 0 := fun h0 => by
      have := congr_fun (congr_fun (congr_arg Subtype.val h0) 0) 0; simp [E01] at this
    have hker_dim : Module.finrank ℂ (LinearMap.ker C2) ≤ 1 :=
      (Submodule.finrank_mono hker_le1).trans (finrank_span_singleton hE01_ne).le
    have hrn := LinearMap.finrank_range_add_finrank_ker C2
    rw [hC2_top, finrank_top] at hrn; simp at hrn; omega
  -- Now `dim range C2 = 1`: pick nonzero `c = ![c0, c1]` spanning `range C2`!
  -- By `hpol`, `range R2` is orthogonal to `c` (so `range R2 = span {![-c1, c0]}` of dim 1)!
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC2_ne
  have hC2_eq : LinearMap.range C2 = Submodule.span ℂ ({c} : Set (Fin 2 → ℂ)) :=
    (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hc_mem))
      (by rw [finrank_span_singleton hc_ne, hC2_dim1])).symm
  -- Build an invertible `2 × 2` orthogonal-change `S2` (extended to `S3 = blockDiag(S2, 1)`) so `c ↦ ![1, 0]`!
  -- Even simpler: work directly with `v_orth := ![-c 1, c 0, 0]` and `u_orth := ![c 0, c 1, 0]`?
  -- Check: for every `N ∈ W'`, `C2 N = α(N) • c`, and `R2 N = β(N) • ![-c 1, c 0]`!
  let cPerp : Fin 2 → ℂ := ![-c 1, c 0]
  have hcPerp_ne : cPerp ≠ 0 := fun h0 => hc_ne (by
    ext i; fin_cases i
    · simpa [cPerp] using congr_fun h0 1
    · have := congr_fun h0 0; simp [cPerp] at this; exact this)
  obtain ⟨⟨Nc, hNc⟩, hNc_eq⟩ := hc_mem
  have hNc_c : Nc 0 2 = c 0 ∧ Nc 1 2 = c 1 := ⟨congr_fun hNc_eq 0, congr_fun hNc_eq 1⟩
  have hR2_orth : ∀ N ∈ W', c 0 * N 2 0 + c 1 * N 2 1 = 0 := fun N hN => by
    have hN_c : C2 ⟨N, hN⟩ ∈ Submodule.span ℂ ({c} : Set _) := hC2_eq ▸ ⟨⟨N, hN⟩, rfl⟩
    rw [Submodule.mem_span_singleton] at hN_c; rcases hN_c with ⟨γ, hγ⟩
    have hN02 : N 0 2 = γ * c 0 := (congr_fun hγ 0).symm
    have hN12 : N 1 2 = γ * c 1 := (congr_fun hγ 1).symm
    have hNc_q := (hW'_22_quad Nc hNc).2
    rw [hNc_c.1, hNc_c.2] at hNc_q
    have hp := hpol Nc hNc N hN
    rw [hNc_c.1, hNc_c.2, hN02, hN12] at hp
    linear_combination hp - γ * hNc_q
  -- Pick `Nr ∈ W'` with `R2 Nr ≠ 0`; show `∀ N ∈ W', cPerp ⬝ᵥ (N_{0..1, 0..1} *ᵥ c) = 0` (i.e. `n10 = 0` in normalized basis)!
  obtain ⟨r, ⟨⟨Nr, hNr⟩, hNr_eq⟩, hr_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hR2_ne
  -- Extract explicit linear functionals `γLin, δLin : W' →ₗ[ℂ] ℂ` with `C2 N = γLin N • c` and `R2 N = δLin N • cPerp`!
  have hc_or : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
    by_contra hboth; push Not at hboth
    exact hc_ne (by ext i; fin_cases i; exact hboth.1; exact hboth.2)
  let γLin : W' →ₗ[ℂ] ℂ :=
    if hc0 : c 0 ≠ 0 then
      { toFun := fun N => (c 0)⁻¹ * N.val 0 2
        map_add' := fun _ _ => by simp [mul_add]
        map_smul' := fun _ _ => by simp [mul_left_comm] }
    else
      { toFun := fun N => (c 1)⁻¹ * N.val 1 2
        map_add' := fun _ _ => by simp [mul_add]
        map_smul' := fun _ _ => by simp [mul_left_comm] }
  let δLin : W' →ₗ[ℂ] ℂ :=
    { toFun := fun N => if c 0 ≠ 0 then (c 0)⁻¹ * N.val 2 1 else -(c 1)⁻¹ * N.val 2 0
      map_add' := fun _ _ => by by_cases hc0 : c 0 ≠ 0 <;> simp [hc0, mul_add]
      map_smul' := fun _ _ => by by_cases hc0 : c 0 ≠ 0 <;> simp [hc0, mul_left_comm] }
  have hγ_eq : ∀ N : W', N.val 0 2 = γLin N * c 0 ∧ N.val 1 2 = γLin N * c 1 := fun N => by
    have hN_c : C2 N ∈ Submodule.span ℂ ({c} : Set _) := hC2_eq ▸ ⟨N, rfl⟩
    rw [Submodule.mem_span_singleton] at hN_c; rcases hN_c with ⟨γ, hγ⟩
    have h0 : N.val 0 2 = γ * c 0 := (congr_fun hγ 0).symm
    have h1 : N.val 1 2 = γ * c 1 := (congr_fun hγ 1).symm
    by_cases hc0 : c 0 ≠ 0
    · have hγval : γLin N = γ := by simp [γLin, hc0, h0]; field_simp [hc0]
      rw [hγval]; exact ⟨h0, h1⟩
    · have hc1 : c 1 ≠ 0 := hc_or.resolve_left hc0
      have hγval : γLin N = γ := by simp [γLin, hc0, h1]; field_simp [hc1]
      rw [hγval]; exact ⟨h0, h1⟩
  have hδ_eq : ∀ N : W', N.val 2 0 = δLin N * (-c 1) ∧ N.val 2 1 = δLin N * c 0 := fun N => by
    have horth := hR2_orth N.val N.2
    by_cases hc0 : c 0 ≠ 0
    · have hδ : δLin N = (c 0)⁻¹ * N.val 2 1 := by simp [δLin, hc0]
      rw [hδ]; constructor
      · field_simp [hc0]; linear_combination horth
      · field_simp [hc0]
    · have hδ : δLin N = -(c 1)⁻¹ * N.val 2 0 := by simp [δLin, hc0]
      push Not at hc0
      have hc1 : c 1 ≠ 0 := hc_or.resolve_left (by simp [hc0])
      rw [hδ, hc0, mul_zero]; constructor
      · field_simp [hc1]
      · rw [hc0, zero_mul, zero_add] at horth
        exact (mul_eq_zero.mp horth).resolve_left hc1
  have hγ_ne : γLin ≠ 0 := by
    intro h0; apply hc_ne
    have h1 := hγ_eq ⟨Nc, hNc⟩; rw [h0] at h1; simp at h1
    have hc0' : c 0 = 0 := hNc_c.1.symm.trans h1.1
    have hc1' : c 1 = 0 := hNc_c.2.symm.trans h1.2
    ext i; fin_cases i; exact hc0'; exact hc1'
  have hδ_ne : δLin ≠ 0 := by
    intro h0; apply hr_ne
    have h1 := hδ_eq ⟨Nr, hNr⟩; rw [h0] at h1; simp at h1
    rw [← hNr_eq]; ext i; fin_cases i
    · exact h1.1
    · exact h1.2
  let fLin : W' →ₗ[ℂ] ℂ :=
    { toFun := fun N => (-c 1) * (N.val 0 0 * c 0 + N.val 0 1 * c 1) +
        c 0 * (N.val 1 0 * c 0 + N.val 1 1 * c 1)
      map_add' := fun _ _ => by simp only [Submodule.coe_add, Matrix.add_apply]; ring
      map_smul' := fun _ _ => by simp only [Submodule.coe_smul_of_tower, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have htriple : ∀ N : W', γLin N * δLin N * fLin N = 0 := fun N => by
    have hd := hW'_det N.val N.2
    have h22 := (hW'_22_quad N.val N.2).1
    obtain ⟨h02, h12⟩ := hγ_eq N
    obtain ⟨h20, h21⟩ := hδ_eq N
    rw [Matrix.det_fin_three] at hd
    rw [h02, h12, h20, h21, h22] at hd
    dsimp only [fLin, LinearMap.coe_mk, AddHom.coe_mk]
    linear_combination hd
  have hf_zero : fLin = 0 :=
    ((linear_triple_prod_zero_r4 γLin δLin fLin htriple).resolve_left hγ_ne).resolve_left hδ_ne
  -- Build dim-2 `(V', U')` for `W'`: `V' = span {![-c 1, c 0, 0], ![0, 0, 1]}`, `U' = span {![c 0, c 1, 0], ![0, 0, 1]}`!
  let v0 : Qudit 3 := ![-c 1, c 0, 0]
  let u0 : Qudit 3 := ![c 0, c 1, 0]
  let e2 : Qudit 3 := ![0, 0, 1]
  have hv_li : LinearIndependent ℂ ![v0, e2] := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
    have hg1 : g 1 = 0 := by simpa [v0, e2] using congr_fun hg 2
    have hg0 : g 0 = 0 := by
      have h0 := congr_fun hg 0; have h1 := congr_fun hg 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v0, e2, hg1,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at h0 h1
      rcases hc_or with hc0 | hc1
      · exact (mul_eq_zero.mp h1).resolve_right hc0
      · exact (mul_eq_zero.mp h0).resolve_right (neg_ne_zero.mpr hc1)
    intro i; fin_cases i; exact hg0; exact hg1
  have hu_li : LinearIndependent ℂ ![u0, e2] := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
    have hg1 : g 1 = 0 := by simpa [u0, e2] using congr_fun hg 2
    have hg0 : g 0 = 0 := by
      have h0 := congr_fun hg 0; have h1 := congr_fun hg 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, u0, e2, hg1,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at h0 h1
      rcases hc_or with hc0 | hc1
      · exact (mul_eq_zero.mp h0).resolve_right hc0
      · exact (mul_eq_zero.mp h1).resolve_right hc1
    intro i; fin_cases i; exact hg0; exact hg1
  let V' : Submodule ℂ (Qudit 3) := Submodule.span ℂ (Set.range ![v0, e2])
  let U' : Submodule ℂ (Qudit 3) := Submodule.span ℂ (Set.range ![u0, e2])
  have hV'_dim : Module.finrank ℂ V' = 2 := by rw [finrank_span_eq_card hv_li, Fintype.card_fin]
  have hU'_dim : Module.finrank ℂ U' = 2 := by rw [finrank_span_eq_card hu_li, Fintype.card_fin]
  have hW'_kill : ∀ N ∈ W', ∀ v ∈ V', ∀ u ∈ U', v ⬝ᵥ (N *ᵥ u) = 0 := by
    intro N hN v hv u hu
    have hgen : ∀ i j : Fin 2, (![v0, e2] i) ⬝ᵥ (N *ᵥ (![u0, e2] j)) = 0 := fun i j => by
      obtain ⟨h02, h12⟩ := hγ_eq ⟨N, hN⟩
      obtain ⟨h20, h21⟩ := hδ_eq ⟨N, hN⟩
      dsimp only at h02 h12 h20 h21
      have h22 := (hW'_22_quad N hN).1
      have hfN : fLin ⟨N, hN⟩ = 0 := congr_arg (fun φ : W' →ₗ[ℂ] ℂ => φ ⟨N, hN⟩) hf_zero
      fin_cases i <;> fin_cases j
      · change v0 ⬝ᵥ (N *ᵥ u0) = 0
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, v0, u0]
        dsimp only [fLin, LinearMap.coe_mk, AddHom.coe_mk] at hfN
        linear_combination hfN
      · change v0 ⬝ᵥ (N *ᵥ e2) = 0
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, v0, e2]; rw [h02, h12]; ring
      · change e2 ⬝ᵥ (N *ᵥ u0) = 0
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, e2, u0]; rw [h20, h21]; ring
      · change e2 ⬝ᵥ (N *ᵥ e2) = 0
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, e2, h22]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨j, rfl⟩; exact hgen i j
      · simp
      · intro _ _ _ _ h1 h2; rw [Matrix.mulVec_add, dotProduct_add, h1, h2, add_zero]
      · intro _ _ _ h1; rw [Matrix.mulVec_smul, dotProduct_smul, h1, smul_zero]
    · simp
    · intro _ _ _ _ h1 h2; rw [add_dotProduct, h1, h2, add_zero]
    · intro _ _ _ h1; rw [smul_dotProduct, h1, smul_zero]
  -- Pull `(V', U')` back to `W` via `Pmatᵀ` and `Qmat`!
  have hPt_inj : Function.Injective Pmatᵀ.mulVecLin := fun v₁ v₂ h1 => by
    have h2 := congr_arg (Pinvᵀ *ᵥ ·) h1
    simp only [Matrix.mulVecLin_apply] at h2
    have hPP : Pmat * Pinv = 1 := Matrix.nonsing_inv_mul Pinv hPinv_unit
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      hPP, Matrix.transpose_one, Matrix.one_mulVec, Matrix.one_mulVec] at h2
    exact h2
  have hQ_inj : Function.Injective Qmat.mulVecLin := fun u₁ u₂ h1 => by
    have h2 := congr_arg (Qmat⁻¹ *ᵥ ·) h1
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQ_unit] using h2
  refine ⟨V'.map Pmatᵀ.mulVecLin, U'.map Qmat.mulVecLin,
    by rw [← (Submodule.equivMapOfInjective Pmatᵀ.mulVecLin hPt_inj V').finrank_eq, hV'_dim],
    by rw [← (Submodule.equivMapOfInjective Qmat.mulVecLin hQ_inj U').finrank_eq, hU'_dim], ?_⟩
  rintro M hM _ ⟨v', hv', rfl⟩ _ ⟨u', hu', rfl⟩
  have hcalc : (Pmatᵀ *ᵥ v') ⬝ᵥ (M *ᵥ (Qmat *ᵥ u')) = v' ⬝ᵥ ((Pmat * M * Qmat) *ᵥ u') := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    ring
  simp only [Matrix.mulVecLin_apply]
  rw [hcalc]
  exact hW'_kill (conjEquiv M) ⟨M, hM, rfl⟩ v' hv' u' hu'

/-- **Theorem B1 — Universal Qutrit Singular-Relation Theorem (ALL ranks `r = 0..9`, NO PSD/symmetry)**:
    For EVERY two-qutrit interaction `h : TwoQuditOp 3` (of ANY rank `r = 0..9`!), if every
    `3 × 3` matrix in `rowSpaceQ h` is singular (`det = 0`), then there exists a nonzero vector
    `x : Qudit 3` such that `|x⟩ ⊗ |x⟩ ∈ opKerQ h`! -/
theorem qutrit_singular_rowSpace_exists_prodState (h : TwoQuditOp 3)
    (hsing : ∀ M ∈ rowSpaceQ h, (toMat3 M).det = 0) :
    ∃ x : Qudit 3, x ≠ 0 ∧ tensorVecQ x x ∈ opKerQ h := by
  classical
  let toMat3Equiv : TwoQudit 3 ≃ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
    { toFun := toMat3, invFun := fun M p => M p.1 p.2
      left_inv := fun _ => rfl, right_inv := fun _ => by ext a b; rfl
      map_add' := toMat3_add, map_smul' := toMat3_smul }
  let W : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) := (rowSpaceQ h).map toMat3Equiv.toLinearMap
  have hW_dim : Module.finrank ℂ W = Module.finrank ℂ (rowSpaceQ h) :=
    LinearEquiv.finrank_map_eq toMat3Equiv (rowSpaceQ h)
  have hW_det : ∀ A ∈ W, A.det = 0 := by rintro _ ⟨M, hM, rfl⟩; exact hsing M hM
  by_cases hcr : ∃ v : Qudit 3, v ≠ 0 ∧ ∀ A ∈ W, A *ᵥ v = 0
  · rcases hcr with ⟨v, hv_ne, hv0⟩
    refine ⟨v, hv_ne, (tensorSelf_mem_opKerQ_iff_mat3 h v).mpr fun M hM => ?_⟩
    rw [hv0 (toMat3 M) ⟨M, hM, rfl⟩, dotProduct_zero]
  · by_cases hcl : ∃ u : Qudit 3, u ≠ 0 ∧ ∀ A ∈ W, Aᵀ *ᵥ u = 0
    · rcases hcl with ⟨u, hu_ne, hu0⟩
      refine ⟨u, hu_ne, (tensorSelf_mem_opKerQ_iff_mat3 h u).mpr fun M hM => ?_⟩
      have hsym : u ⬝ᵥ (toMat3 M *ᵥ u) = ((toMat3 M)ᵀ *ᵥ u) ⬝ᵥ u := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_three]; ring
      rw [hsym, hu0 (toMat3 M) ⟨M, hM, rfl⟩, zero_dotProduct]
    · push Not at hcr hcl
      have hno_right : ∀ v : Qudit 3, (∀ A ∈ W, A *ᵥ v = 0) → v = 0 := fun v hv => by
        by_contra hv_ne; rcases hcr v hv_ne with ⟨A, hA, hne⟩; exact hne (hv A hA)
      have hno_left : ∀ u : Qudit 3, (∀ A ∈ W, Aᵀ *ᵥ u = 0) → u = 0 := fun u hu => by
        by_contra hu_ne; rcases hcl u hu_ne with ⟨A, hA, hne⟩; exact hne (hu A hA)
      by_cases hle2 : Module.finrank ℂ (rowSpaceQ h) ≤ 2
      · exact exists_prodState_of_symRank_lt h (lt_of_le_of_lt (symQuadSpace_finrank_le_rowSpace h) (by omega))
      · by_cases heq3 : Module.finrank ℂ (rowSpaceQ h) = 3
        · have hW3 : Module.finrank ℂ W = 3 := hW_dim.trans heq3
          let bW : Module.Basis (Fin 3) ℂ W := Module.finBasisOfFinrankEq ℂ W hW3
          let Mlin : Qudit 3 →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
            { toFun := fun z => ∑ i : Fin 3, z i • (bW i).val
              map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
              map_smul' := fun _ _ => by simp [Finset.smul_sum, smul_smul] }
          have hMlin_mem : ∀ z : Qudit 3, Mlin z ∈ W := fun z => by
            change (∑ i : Fin 3, z i • (bW i).val) ∈ W
            exact Submodule.sum_mem W fun i _ => W.smul_mem (z i) (bW i).2
          have hMlin_surj : ∀ A ∈ W, ∃ z : Qudit 3, Mlin z = A := fun A hA => by
            refine ⟨fun i => bW.repr ⟨A, hA⟩ i, ?_⟩
            have hrep := congr_arg Subtype.val (bW.sum_repr ⟨A, hA⟩)
            simpa only [Mlin, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum,
              Submodule.coe_smul_of_tower] using hrep
          have hM_no_right : ∀ v : Qudit 3, (∀ z : Qudit 3, Mlin z *ᵥ v = 0) → v = 0 := fun v hv =>
            hno_right v fun A hA => by rcases hMlin_surj A hA with ⟨z, rfl⟩; exact hv z
          have hM_no_left : ∀ u : Qudit 3, (∀ z : Qudit 3, (Mlin z)ᵀ *ᵥ u = 0) → u = 0 := fun u hu =>
            hno_left u fun A hA => by rcases hMlin_surj A hA with ⟨z, rfl⟩; exact hu z
          rcases singular_mat3_space_classification Mlin (fun z => hW_det _ (hMlin_mem z))
              hM_no_right hM_no_left with ⟨U, hU_dim, w, hcomp⟩ | ⟨P, Q, hP, hQ, hskew⟩
          · -- Compression case: `V_w := w^⊥` (dim ≥ 2) and `U` (dim 2) give `x ⊗ x ∈ opKerQ h`!
            let evW : Qudit 3 →ₗ[ℂ] ℂ :=
              { toFun := fun v => v ⬝ᵥ w, map_add' := fun _ _ => add_dotProduct _ _ _,
                map_smul' := fun _ _ => smul_dotProduct _ _ _ }
            have hVw_ge2 : 2 ≤ Module.finrank ℂ (LinearMap.ker evW) := by
              have hrn := LinearMap.finrank_range_add_finrank_ker evW
              have hle1 : Module.finrank ℂ (LinearMap.range evW) ≤ 1 := (Submodule.finrank_le _).trans (by simp)
              have h3 : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
              omega
            refine exists_prodState_of_compression22 h (LinearMap.ker evW) U hVw_ge2 hU_dim.ge ?_
            intro M hM v hv u hu
            rcases hMlin_surj (toMat3 M) ⟨M, hM, rfl⟩ with ⟨z, hz⟩
            rw [← hz]
            have hm := hcomp z u hu
            rw [Submodule.mem_span_singleton] at hm; rcases hm with ⟨α, hα⟩
            rw [← hα, dotProduct_smul, show v ⬝ᵥ w = 0 from hv, smul_zero]
          · -- `so₃` case: pick eigenvector `x ≠ 0` of `Q * (P⁻¹)ᵀ` (`Q * (P⁻¹)ᵀ *ᵥ x = μ • x`)!
            let T : Module.End ℂ (Qudit 3) := (Q * (P⁻¹)ᵀ).mulVecLin
            have : Nontrivial (Qudit 3) := Module.nontrivial_of_finrank_pos (R := ℂ) (by simp [Qudit])
            obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
            obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
            have hTx : (Q * (P⁻¹)ᵀ) *ᵥ x = μ • x := (Module.End.mem_eigenspace_iff).mp hx_mem
            have hPinvx : (P⁻¹)ᵀ *ᵥ x = μ • (Q⁻¹ *ᵥ x) := by
              have h1 := congr_arg (Q⁻¹ *ᵥ ·) hTx
              rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQ,
                Matrix.one_mul, Matrix.mulVec_smul] at h1
              exact h1
            refine ⟨x, hx_ne, (tensorSelf_mem_opKerQ_iff_mat3 h x).mpr fun M hM => ?_⟩
            rcases hMlin_surj (toMat3 M) ⟨M, hM, rfl⟩ with ⟨z, hz⟩
            rw [← hz]
            let A : Matrix (Fin 3) (Fin 3) ℂ := P * Mlin z * Q
            have hA_skew : Aᵀ = -A := hskew z
            have hMlin_eq : Mlin z = P⁻¹ * A * Q⁻¹ := by
              simp only [A, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ, Matrix.mul_one]
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul]
            let y : Qudit 3 := Q⁻¹ *ᵥ x
            have hcalc : x ⬝ᵥ (Mlin z *ᵥ x) = ((P⁻¹)ᵀ *ᵥ x) ⬝ᵥ (A *ᵥ y) := by
              rw [hMlin_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
              change x ⬝ᵥ (P⁻¹ *ᵥ (A *ᵥ y)) = ((P⁻¹)ᵀ *ᵥ x) ⬝ᵥ (A *ᵥ y)
              simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_three]; ring
            have hskew_quad : y ⬝ᵥ (A *ᵥ y) = 0 := by
              have h1 : y ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (Aᵀ *ᵥ y) := by
                simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_three]; ring
              rw [hA_skew, Matrix.neg_mulVec, dotProduct_neg] at h1
              linear_combination h1 / 2
            rw [hcalc, hPinvx, smul_dotProduct, hskew_quad, smul_zero]
        · -- `4 ≤ dim W`: apply `singular_mat3_dim_ge_four_compression` + `exists_prodState_of_compression22`!
          obtain ⟨V, U, hV, hU, hkill⟩ :=
            singular_mat3_dim_ge_four_compression W (by omega) hW_det hno_right hno_left
          exact exists_prodState_of_compression22 h V U hV.ge hU.ge
            fun M hM v hv u hu => hkill (toMat3 M) ⟨M, hM, rfl⟩ v hv u hu

/-- **Corollary B1 — All-4-Geometry Frustration-Freeness for Singular-Relation Qutrits (ALL ranks)**:
    Every qutrit interaction `h : TwoQuditOp 3` whose `rowSpaceQ h` consists solely of singular
    `3 × 3` matrices is frustration-free across ALL FOUR lattice geometries (`1D open`, `1D periodic`,
    `2D open`, `2D periodic`) at EVERY lattice size! -/
theorem qutrit_singular_rowSpace_ff_all_geometries (h : TwoQuditOp 3)
    (hsing : ∀ M ∈ rowSpaceQ h, (toMat3 M).det = 0) :
    (∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∀ L : ℕ, 2 ≤ L → IsFF1DPeriodicQ h L) ∧
    (∀ L : ℕ, IsFF2DOpenQ h h L) ∧
    (∀ L : ℕ, 2 ≤ L → IsFF2DPeriodicQ h h L) :=
  prodStateQ_ff_all_geometries h (qutrit_singular_rowSpace_exists_prodState h hsing)

end SingularRelations


/-! ### Part 2: Theorem B2 (Segre Self-Projection), Theorem B3 (Interior Sub-Kernel Cascade),
    & Universal Surjective-Contraction Sub-Kernel Collapse (ALL `d ≥ 1`, ALL ranks) -/

section SegreAndSubKernel

/-- **Theorem B2 — Segre Correspondence Self-Projection Theorem (ALL `d ≥ 1`, ALL ranks)**:
    If `S ⊆ (ℂ^d \ {0}) × (ℂ^d \ {0})` is any nonempty correspondence contained in `ℙ(opKerQ h) ∩ Σ`
    satisfying the self-projection condition `π₂(S) ⊆ π₁(S)` (`∀ (u, v) ∈ S, ∃ w, (v, w) ∈ S`),
    then `h` admits nonzero 1D open product ground states for EVERY chain length `L : ℕ`! -/
theorem segre_self_proj_ff {d : ℕ} (h : TwoQuditOp d)
    (S : Set (Qudit d × Qudit d))
    (hS_ne : S.Nonempty)
    (hS_nz : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0)
    (hS_ker : ∀ p ∈ S, tensorVecQ p.1 p.2 ∈ opKerQ h)
    (hS_proj : ∀ p ∈ S, ∃ w : Qudit d, (p.2, w) ∈ S) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  classical
  rcases hS_ne with ⟨p₀, hp₀⟩
  let step : {p : Qudit d × Qudit d // p ∈ S} → {p : Qudit d × Qudit d // p ∈ S} := fun q =>
    ⟨(q.1.2, Classical.choose (hS_proj q.1 q.2)), Classical.choose_spec (hS_proj q.1 q.2)⟩
  let chain : ℕ → {p : Qudit d × Qudit d // p ∈ S} := fun n => step^[n] ⟨p₀, hp₀⟩
  have hchain_succ : ∀ n : ℕ, (chain (n + 1)).1.1 = (chain n).1.2 := fun n => by
    simp only [chain, Function.iterate_succ_apply', step]
  intro L
  let v : Fin L → Qudit d := fun i => (chain i.val).1.1
  have hv_ne : ∀ i : Fin L, v i ≠ 0 := fun i => (hS_nz _ (chain i.val).2).1
  refine ⟨prodStateQ v, prodStateQ_ne_zero hv_ne, fun i hi => ?_⟩
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  rw [applyTwoSiteQ_eq_zero_iff h hne]
  intro t
  rw [sliceQ_prodStateQ v hne t]
  refine (opKerQ h).smul_mem _ ?_
  have hnext : v ⟨i.val + 1, hi⟩ = (chain i.val).1.2 := hchain_succ i.val
  change tensorVecQ (v i) (v ⟨i.val + 1, hi⟩) ∈ opKerQ h
  rw [hnext]
  exact hS_ker _ (chain i.val).2

/-- Immediate 3-cycle corollary of `segre_self_proj_ff`: if `u, v, w ≠ 0` satisfy
    `u ⊗ v, v ⊗ w, w ⊗ u ∈ opKerQ h`, then `∀ L, IsFF1DOpenQ h L`. -/
lemma period3_of_segre_self_proj {d : ℕ} {h : TwoQuditOp d} {u v w : Qudit d}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (huv : tensorVecQ u v ∈ opKerQ h)
    (hvw : tensorVecQ v w ∈ opKerQ h)
    (hwu : tensorVecQ w u ∈ opKerQ h) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  refine segre_self_proj_ff h {(u, v), (v, w), (w, u)} ⟨(u, v), by simp⟩ ?_ ?_ ?_
  · rintro p (rfl | rfl | rfl) <;> exact ⟨‹_›, ‹_›⟩
  · rintro p (rfl | rfl | rfl) <;> assumption
  · rintro p (rfl | rfl | rfl)
    · exact ⟨w, by simp⟩
    · exact ⟨u, by simp⟩
    · exact ⟨v, by simp⟩

/-- Universal contiguous subwindow lemma: fixing all sites outside `[off, off + len)` of any
    `Ψ ∈ GroundSpace1DOpenQ h N` yields a state in `GroundSpace1DOpenQ h len`. -/
lemma window_mem_groundSpace1DOpenQ {d N off len : ℕ} {h : TwoQuditOp d}
    (hoff : off + len ≤ N) {Ψ : QState d (Fin N)} (hΨ : Ψ ∈ GroundSpace1DOpenQ h N)
    (bg : Fin N → Fin d) :
    (fun u : Fin len → Fin d =>
      Ψ (fun k : Fin N => if hk : off ≤ k.val ∧ k.val < off + len then u ⟨k.val - off, by omega⟩ else bg k)) ∈
      GroundSpace1DOpenQ h len := by
  intro i hi
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  rw [applyTwoSiteQ_eq_zero_iff h hne]
  intro t
  let j : Fin N := ⟨off + i.val, by omega⟩
  have hj : j.val + 1 < N := by dsimp [j]; omega
  have hnej : j ≠ ⟨j.val + 1, hj⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  let bg' : Fin N → Fin d := fun k =>
    if hk : off ≤ k.val ∧ k.val < off + len then t ⟨k.val - off, by omega⟩ else bg k
  have hsat := (applyTwoSiteQ_eq_zero_iff h hnej Ψ).mp (hΨ j hj) bg'
  convert hsat using 1
  ext ⟨a, b⟩
  simp only [sliceQ]
  congr 1; funext k
  simp only [setTwoQ, bg']
  by_cases hkj : k = j
  · subst hkj
    have h1 : off ≤ j.val ∧ j.val < off + len := ⟨by dsimp [j]; omega, by dsimp [j]; omega⟩
    have h2 : (⟨j.val - off, by omega⟩ : Fin len) = i := by apply Fin.ext; dsimp [j]; omega
    simp [h1, h2]
  · by_cases hkj1 : k = ⟨j.val + 1, hj⟩
    · subst hkj1
      have h1 : off ≤ j.val + 1 ∧ j.val + 1 < off + len := ⟨by dsimp [j]; omega, by dsimp [j]; omega⟩
      have h2 : (⟨j.val + 1 - off, by omega⟩ : Fin len) = ⟨i.val + 1, hi⟩ := by apply Fin.ext; dsimp [j]; omega
      simp [hkj, h1, h2, hne.symm]
    · by_cases h1 : off ≤ k.val ∧ k.val < off + len
      · have hne1 : (⟨k.val - off, by omega⟩ : Fin len) ≠ i := fun e => hkj (by
          apply Fin.ext; have := congr_arg Fin.val e; dsimp [j] at this ⊢; omega)
        have hne2 : (⟨k.val - off, by omega⟩ : Fin len) ≠ ⟨i.val + 1, hi⟩ := fun e => hkj1 (by
          apply Fin.ext; have := congr_arg Fin.val e; dsimp [j] at this ⊢; omega)
        simp [hkj, hkj1, h1, hne1, hne2]
      · simp [hkj, hkj1, h1]

/-- Helper embedding a two-qudit pair `xy` at bond `(p, p + 1)` inside `Fin (p + q + 2)` with
    `p` left background sites `a` and `q` right background sites `b`. -/
def patch2 {d : ℕ} (p q : ℕ) (a : Fin p → Fin d) (b : Fin q → Fin d)
    (xy : Fin d × Fin d) : Fin (p + q + 2) → Fin d := fun k =>
  if h1 : k.val < p then a ⟨k.val, h1⟩
  else if h2 : k.val = p then xy.1
  else if h3 : k.val = p + 1 then xy.2
  else b ⟨k.val - (p + 2), by omega⟩

/-- **Interior `(p, q)` Sub-Kernel `S_{p,q}(h) ≤ opKerQ h`**:
    The span of all interior two-site slices at bond `(p, p + 1)` of `(p + q + 2)`-site
    1D open ground states `Φ ∈ GroundSpace1DOpenQ h (p + q + 2)`. -/
def subKernelPQ {d : ℕ} (h : TwoQuditOp d) (p q : ℕ) : Submodule ℂ (TwoQudit d) :=
  Submodule.span ℂ { M : TwoQudit d |
    ∃ Φ ∈ GroundSpace1DOpenQ h (p + q + 2), ∃ (a : Fin p → Fin d) (b : Fin q → Fin d),
      M = fun xy => Φ (patch2 p q a b xy) }

lemma subKernelPQ_le_opKerQ {d : ℕ} (h : TwoQuditOp d) (p q : ℕ) :
    subKernelPQ h p q ≤ opKerQ h := by
  rw [subKernelPQ, Submodule.span_le]
  rintro _ ⟨Φ, hΦ, a, b, rfl⟩
  let idx : Fin (p + q + 2) := ⟨p, by omega⟩
  have hidx : idx.val + 1 < p + q + 2 := by dsimp [idx]; omega
  have hne : idx ≠ ⟨idx.val + 1, hidx⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  by_cases hd : 0 < d
  · have hsat0 := (applyTwoSiteQ_eq_zero_iff h hne Φ).mp (hΦ idx hidx)
      (patch2 p q a b (⟨0, hd⟩, ⟨0, hd⟩))
    have heq : (fun xy => Φ (patch2 p q a b xy)) =
        sliceQ Φ idx ⟨idx.val + 1, hidx⟩ (patch2 p q a b (⟨0, hd⟩, ⟨0, hd⟩)) := by
      ext ⟨x, y⟩; simp only [sliceQ]; congr 1; funext k
      simp only [patch2, setTwoQ]
      by_cases h1 : k.val < p
      · have hk1 : k ≠ idx := fun e => by have := congr_arg Fin.val e; dsimp [idx] at this; omega
        have hk2 : k ≠ ⟨idx.val + 1, hidx⟩ := fun e => by have := congr_arg Fin.val e; dsimp [idx] at this; omega
        simp [h1, hk1, hk2]
      · by_cases h2 : k.val = p
        · have hk1 : k = idx := Fin.ext (by dsimp [idx]; exact h2)
          simp [hk1, idx]
        · by_cases h3 : k.val = p + 1
          · have hk2 : k = ⟨idx.val + 1, hidx⟩ := Fin.ext (by dsimp [idx]; exact h3)
            simp [hk2, idx]
          · have hk1 : k ≠ idx := fun e => by have := congr_arg Fin.val e; dsimp [idx] at this; omega
            have hk2 : k ≠ ⟨idx.val + 1, hidx⟩ := fun e => by have := congr_arg Fin.val e; dsimp [idx] at this; omega
            simp [h1, h2, h3, hk1, hk2]
    rw [heq]; exact hsat0
  · have hd0 : d = 0 := by omega
    subst hd0
    have hz : (fun xy : Fin 0 × Fin 0 => Φ (patch2 p q a b xy)) = 0 := by ext ⟨x, _⟩; exact Fin.elim0 x
    rw [hz]; exact (opKerQ h).zero_mem

/-- **Theorem B3 (Core Reduction)**: If `h` is 1D open FF at length `M + p + q`, then the
    sub-kernel operator `opOfSubspace (subKernelPQ h p q)` is 1D open FF at length `M`! -/
theorem isFF1DOpenQ_subKernelPQ_of_add {d : ℕ} (h : TwoQuditOp d) (p q M : ℕ)
    (hff : IsFF1DOpenQ h (M + p + q)) :
    IsFF1DOpenQ (opOfSubspace (subKernelPQ h p q)) M := by
  rcases hff with ⟨Ψ, hΨ_ne, hΨ_sat⟩
  have hex : ∃ s₀ : Fin (M + p + q) → Fin d, Ψ s₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hΨ_ne (funext hall)
  rcases hex with ⟨s₀, hs₀⟩
  let φ : QState d (Fin M) := fun t =>
    Ψ (fun k : Fin (M + p + q) =>
      if h1 : p ≤ k.val ∧ k.val < p + M then t ⟨k.val - p, by omega⟩ else s₀ k)
  have hφ_ne : φ ≠ 0 := by
    intro h0; apply hs₀
    have h1 := congr_fun h0 (fun i : Fin M => s₀ ⟨p + i.val, by omega⟩)
    have heq : (fun k : Fin (M + p + q) =>
        if h : p ≤ k.val ∧ k.val < p + M then s₀ ⟨p + (k.val - p), by omega⟩ else s₀ k) = s₀ := by
      funext k; split_ifs with hk
      · congr 1; apply Fin.ext; dsimp only; omega
      · rfl
    simpa [φ, heq] using h1
  refine ⟨φ, hφ_ne, fun i hi => ?_⟩
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  rw [applyTwoSiteQ_eq_zero_iff (opOfSubspace (subKernelPQ h p q)) hne, opKerQ_opOfSubspace]
  intro t
  let bg : Fin (M + p + q) → Fin d := fun k =>
    if hk : p ≤ k.val ∧ k.val < p + M then t ⟨k.val - p, by omega⟩ else s₀ k
  let Φ_sub : QState d (Fin (p + q + 2)) := fun u =>
    Ψ (fun k : Fin (M + p + q) =>
      if hk : i.val ≤ k.val ∧ k.val < i.val + (p + q + 2) then u ⟨k.val - i.val, by omega⟩ else bg k)
  have hΦ_sub : Φ_sub ∈ GroundSpace1DOpenQ h (p + q + 2) :=
    window_mem_groundSpace1DOpenQ (by omega : i.val + (p + q + 2) ≤ M + p + q) hΨ_sat bg
  let a_bg : Fin p → Fin d := fun r => bg ⟨i.val + r.val, by omega⟩
  let b_bg : Fin q → Fin d := fun r => bg ⟨i.val + p + 2 + r.val, by omega⟩
  have hslice_eq : sliceQ φ i ⟨i.val + 1, hi⟩ t = fun xy => Φ_sub (patch2 p q a_bg b_bg xy) := by
    ext ⟨x, y⟩
    simp only [sliceQ, φ, Φ_sub]
    congr 1; funext k
    simp only [setTwoQ, patch2, a_bg, b_bg, bg]
    by_cases hk_in : i.val ≤ k.val ∧ k.val < i.val + (p + q + 2)
    · simp only [hk_in]
      by_cases h1 : k.val - i.val < p
      · simp only [h1, ↓reduceDIte]
        have hlt : k.val < p + i.val := by omega
        by_cases hpm : p ≤ k.val ∧ k.val < p + M
        · have hne1 : (⟨k.val - p, by omega⟩ : Fin M) ≠ i := fun e => by have := congr_arg Fin.val e; dsimp at this; omega
          have hne2 : (⟨k.val - p, by omega⟩ : Fin M) ≠ ⟨i.val + 1, hi⟩ := fun e => by have := congr_arg Fin.val e; dsimp at this; omega
          have hidx : i.val + (k.val - i.val) = k.val := by omega
          simp [hpm, hne1, hne2, hidx]
        · have hidx : i.val + (k.val - i.val) = k.val := by omega
          simp [hpm, hidx]
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : k.val - i.val = p
        · simp only [h2, ↓reduceDIte]
          have hpm : p ≤ k.val ∧ k.val < p + M := by omega
          have heq1 : (⟨k.val - p, by omega⟩ : Fin M) = i := Fin.ext (by dsimp; omega)
          simp [hpm, heq1]
        · simp only [h2, ↓reduceDIte]
          by_cases h3 : k.val - i.val = p + 1
          · simp only [h3, ↓reduceDIte]
            have hpm : p ≤ k.val ∧ k.val < p + M := by omega
            have heq2 : (⟨k.val - p, by omega⟩ : Fin M) = ⟨i.val + 1, hi⟩ := Fin.ext (by dsimp; omega)
            simp [hpm, heq2, hne.symm]
          · simp only [h3, ↓reduceDIte]
            have hidx : i.val + p + 2 + (k.val - i.val - (p + 2)) = k.val := by omega
            by_cases hpm : p ≤ k.val ∧ k.val < p + M
            · have hne1 : (⟨k.val - p, by omega⟩ : Fin M) ≠ i := fun e => by have := congr_arg Fin.val e; dsimp at this; omega
              have hne2 : (⟨k.val - p, by omega⟩ : Fin M) ≠ ⟨i.val + 1, hi⟩ := fun e => by have := congr_arg Fin.val e; dsimp at this; omega
              simp [hpm, hne1, hne2, hidx]
            · simp [hpm, hidx]
    · simp only [hk_in, ↓reduceDIte]
      by_cases hpm : p ≤ k.val ∧ k.val < p + M
      · have hne1 : (⟨k.val - p, by omega⟩ : Fin M) ≠ i := fun e => by
          have := congr_arg Fin.val e; dsimp at this; omega
        have hne2 : (⟨k.val - p, by omega⟩ : Fin M) ≠ ⟨i.val + 1, hi⟩ := fun e => by
          have := congr_arg Fin.val e; dsimp at this; omega
        simp [hpm, hne1, hne2]
      · simp [hpm]
  rw [hslice_eq]
  exact Submodule.subset_span ⟨Φ_sub, hΦ_sub, a_bg, b_bg, rfl⟩

/-- **Theorem B3 (Plug-In Cascade — `dim S_{p,q} ≤ 2`, ALL `d ≥ 1`)**:
    `dim (subKernelPQ h p q) ≤ 2` forces exact cutoff `≤ 4 + p + q`! -/
theorem subKernelPQ_dim_le_two_ff {d : ℕ} (h : TwoQuditOp d) (p q : ℕ)
    (hdim : Module.finrank ℂ (subKernelPQ h p q) ≤ 2)
    (hff : IsFF1DOpenQ h (4 + p + q)) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  let hSub := opOfSubspace (subKernelPQ h p q)
  have hker : opKerQ hSub = subKernelPQ h p q := opKerQ_opOfSubspace _
  have h4 : IsFF1DOpenQ hSub 4 := isFF1DOpenQ_subKernelPQ_of_add h p q 4 hff
  have hall := cutoff_1d_open_dimK_le_two hSub (by rw [hker]; exact hdim) h4
  intro L
  exact isFF1DOpenQ_of_opKerQ_le (by rw [hker]; exact subKernelPQ_le_opKerQ h p q) (hall L)

/-- **Theorem B3 (Plug-In Cascade — `dim S_{p,q} ≤ 3`, ALL `d ≥ 1`)**:
    `dim (subKernelPQ h p q) ≤ 3` forces exact cutoff `≤ 5 + p + q`! -/
theorem subKernelPQ_dim_le_three_ff {d : ℕ} (h : TwoQuditOp d) (p q : ℕ)
    (hdim : Module.finrank ℂ (subKernelPQ h p q) ≤ 3)
    (hff : IsFF1DOpenQ h (5 + p + q)) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  let hSub := opOfSubspace (subKernelPQ h p q)
  have hker : opKerQ hSub = subKernelPQ h p q := opKerQ_opOfSubspace _
  have h5 : IsFF1DOpenQ hSub 5 := isFF1DOpenQ_subKernelPQ_of_add h p q 5 hff
  have hall := cutoff_1d_open_dimK_le_three hSub (by rw [hker]; exact hdim) h5
  intro L
  exact isFF1DOpenQ_of_opKerQ_le (by rw [hker]; exact subKernelPQ_le_opKerQ h p q) (hall L)

/-- **Theorem B3 (Plug-In Cascade — `d = 3`, `dim S_{p,q} ≤ 4`)**:
    For qutrits `d = 3`, `dim (subKernelPQ h p q) ≤ 4` forces cutoff `≤ 6 + p + q`! -/
theorem subKernelPQ_dim_le_four_ff (h : TwoQuditOp 3) (p q : ℕ)
    (hdim : Module.finrank ℂ (subKernelPQ h p q) ≤ 4)
    (hff : IsFF1DOpenQ h (6 + p + q)) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  by_cases hle3 : Module.finrank ℂ (subKernelPQ h p q) ≤ 3
  · exact subKernelPQ_dim_le_three_ff h p q hle3 (isFF1DOpenQ_mono (by omega) hff)
  · have hdim4 : Module.finrank ℂ (subKernelPQ h p q) = 4 := by omega
    let hSub := opOfSubspace (subKernelPQ h p q)
    have hker : opKerQ hSub = subKernelPQ h p q := opKerQ_opOfSubspace _
    have h6 : IsFF1DOpenQ hSub 6 := isFF1DOpenQ_subKernelPQ_of_add h p q 6 hff
    have hall := qutrit_dimK_four_1d_open_cutoff_upper hSub (by rw [hker]; exact hdim4) h6
    intro L
    exact isFF1DOpenQ_of_opKerQ_le (by rw [hker]; exact subKernelPQ_le_opKerQ h p q) (hall L)

/-- `subKernelPQ h 0 1 = sliceSpanL3 h` (all `d`). -/
lemma subKernelPQ_zero_one_eq_sliceSpanL3 {d : ℕ} (h : TwoQuditOp d) :
    subKernelPQ h 0 1 = sliceSpanL3 h := by
  apply le_antisymm
  · rw [subKernelPQ, Submodule.span_le]
    rintro _ ⟨Φ, hΦ, a, b, rfl⟩
    refine Submodule.subset_span ⟨Φ, hΦ, b 0, ?_⟩
    ext ⟨x, y⟩; dsimp only; congr 1; funext k; fin_cases k <;> simp [patch2]
  · rw [sliceSpanL3, Submodule.span_le]
    rintro _ ⟨Φ, hΦ, c, rfl⟩
    refine Submodule.subset_span ⟨Φ, hΦ, Fin.elim0, fun _ => c, ?_⟩
    ext ⟨x, y⟩; dsimp only; congr 1; funext k; fin_cases k <;> simp [patch2]

/-- `subKernelPQ h 1 0 = sliceSpanR3 h` (all `d`). -/
lemma subKernelPQ_one_zero_eq_sliceSpanR3 {d : ℕ} (h : TwoQuditOp d) :
    subKernelPQ h 1 0 = sliceSpanR3 h := by
  apply le_antisymm
  · rw [subKernelPQ, Submodule.span_le]
    rintro _ ⟨Φ, hΦ, a, b, rfl⟩
    refine Submodule.subset_span ⟨Φ, hΦ, a 0, ?_⟩
    ext ⟨x, y⟩; dsimp only; congr 1; funext k; fin_cases k <;> simp [patch2]
  · rw [sliceSpanR3, Submodule.span_le]
    rintro _ ⟨Φ, hΦ, a, rfl⟩
    refine Submodule.subset_span ⟨Φ, hΦ, fun _ => a, Fin.elim0, ?_⟩
    ext ⟨x, y⟩; dsimp only; congr 1; funext k; fin_cases k <;> simp [patch2]

/-- Direct cutoff `≤ 6` whenever `dim (sliceSpanL3 h) ≤ 3` (ALL `d ≥ 1`, ALL ranks). -/
theorem sliceSpanL3_dim_le_three_ff {d : ℕ} (h : TwoQuditOp d)
    (hdim : Module.finrank ℂ (sliceSpanL3 h) ≤ 3) (h6 : IsFF1DOpenQ h 6) :
    ∀ L : ℕ, IsFF1DOpenQ h L :=
  subKernelPQ_dim_le_three_ff h 0 1 (by rw [subKernelPQ_zero_one_eq_sliceSpanL3]; exact hdim) h6

/-- Direct cutoff `≤ 6` whenever `dim (sliceSpanR3 h) ≤ 3` (ALL `d ≥ 1`, ALL ranks). -/
theorem sliceSpanR3_dim_le_three_ff {d : ℕ} (h : TwoQuditOp d)
    (hdim : Module.finrank ℂ (sliceSpanR3 h) ≤ 3) (h6 : IsFF1DOpenQ h 6) :
    ∀ L : ℕ, IsFF1DOpenQ h L :=
  subKernelPQ_dim_le_three_ff h 1 0 (by rw [subKernelPQ_one_zero_eq_sliceSpanR3]; exact hdim) h6

/-- Helper: exact algebraic duality `QuadAlg R L ≃ₗ Module.Dual ℂ (GroundSpace1DOpenQ h L)`
    (all `d`, `h`, `L`). -/
private lemma exists_quadAlg_rep_of_dual {d L : ℕ} (h : TwoQuditOp d)
    (φ : GroundSpace1DOpenQ h L →ₗ[ℂ] ℂ) :
    ∃ v : QState d (Fin L), ∀ Φ : GroundSpace1DOpenQ h L, φ Φ = v ⬝ᵥ Φ.val := by
  classical
  let R := rowSpaceQ h
  let pair : QuadAlg R L →ₗ[ℂ] Module.Dual ℂ (GroundSpace1DOpenQ h L) :=
    Submodule.liftQ (QuadIdeal R L)
      { toFun := fun v =>
          { toFun := fun Φ => v ⬝ᵥ Φ.val
            map_add' := fun _ _ => by simp [dotProduct_add]
            map_smul' := fun _ _ => by simp [dotProduct_smul] }
        map_add' := fun _ _ => by ext Φ; simp [add_dotProduct]
        map_smul' := fun _ _ => by ext Φ; simp [smul_dotProduct] }
      (fun v hv => by
        rw [LinearMap.mem_ker]; ext Φ; exact dotProduct_eq_zero_of_mem_quadIdeal h hv Φ.2)
  have hpair_inj : Function.Injective pair := by
    rw [injective_iff_map_eq_zero]; intro u hu
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R L) u
    change Submodule.Quotient.mk (p := QuadIdeal R L) v = 0
    rw [Submodule.Quotient.mk_eq_zero]
    by_contra hnm
    obtain ⟨Φ, hΦ, hdot⟩ := exists_groundState_dot_ne_zero h hnm
    exact hdot (congr_arg (fun f : Module.Dual ℂ (GroundSpace1DOpenQ h L) => f ⟨Φ, hΦ⟩) hu)
  have hpair_surj : Function.Surjective pair := by
    have hrn := LinearMap.finrank_range_add_finrank_ker pair
    rw [LinearMap.ker_eq_bot.mpr hpair_inj, finrank_bot, add_zero] at hrn
    have hdim_eq : Module.finrank ℂ (QuadAlg R L) =
        Module.finrank ℂ (Module.Dual ℂ (GroundSpace1DOpenQ h L)) := by
      rw [Subspace.dual_finrank_eq, finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (hrn.trans hdim_eq))
  obtain ⟨u, hu⟩ := hpair_surj φ
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal R L) u
  exact ⟨v, fun Φ => (congr_arg (fun f : Module.Dual ℂ (GroundSpace1DOpenQ h L) => f Φ) hu).symm⟩

/-- **Universal Surjective-Contraction Sub-Kernel Collapse (Right Side — ALL `d ≥ 1`, ALL ranks)**:
    If `algMulR (rowSpaceQ h) 3 z : A_3 → A_4` is injective for some `z : Qudit d`, then
    `dim (sliceSpanR3 h) ≤ dim (GroundSpace1DOpenQ h 3)`! -/
theorem finrank_sliceSpanR3_le_of_algMulR_inj {d : ℕ} (h : TwoQuditOp d) (z : Qudit d)
    (hz : Function.Injective (algMulR (rowSpaceQ h) 3 z)) :
    Module.finrank ℂ (sliceSpanR3 h) ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3) := by
  classical
  let R := rowSpaceQ h
  let contractR4 : GroundSpace1DOpenQ h 4 →ₗ[ℂ] GroundSpace1DOpenQ h 3 :=
    { toFun := fun Ψ => ⟨fun s => ∑ e : Fin d, z e * Ψ.val (Fin.snoc s e), by
        have heq : (fun s : Fin 3 → Fin d => ∑ e : Fin d, z e * Ψ.val (Fin.snoc s e)) =
            ∑ e : Fin d, z e • (fun s : Fin 3 → Fin d => Ψ.val (Fin.snoc s e)) := by
          ext s; simp [Finset.sum_apply]
        rw [heq]; exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (snoc_mem_groundSpace1DOpenQ Ψ.2 e)⟩
      map_add' := fun _ _ => by apply Subtype.ext; ext s; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by apply Subtype.ext; ext s; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring }
  -- Step 1: Dualize injectivity of `algMulR R 3 z` to surjectivity of `contractR4 : G_4 → G_3`!
  have hsurj : Function.Surjective contractR4 := by
    rw [← LinearMap.range_eq_top]; by_contra hne
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range contractR4)
    have hC_ne : C ≠ ⊥ := fun hb => hne (by
      have htop := hC.sup_eq_top; rw [hb, sup_bot_eq] at htop; exact htop)
    obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
    let C' : Submodule ℂ (QState d (Fin 3)) := C.map (GroundSpace1DOpenQ h 3).subtype
    let eC : C ≃ₗ[ℂ] C' := Submodule.equivMapOfInjective (GroundSpace1DOpenQ h 3).subtype Subtype.val_injective C
    let bC : Module.Basis (Fin (Module.finrank ℂ C')) ℂ C := (Module.finBasis ℂ C').map eC.symm
    have hex_i : ∃ i, bC.repr ⟨c, hc_mem⟩ i ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : bC.repr ⟨c, hc_mem⟩ = 0 := Finsupp.ext fun i => hall i
      have hc0 : (⟨c, hc_mem⟩ : C) = 0 := bC.repr.injective (h0.trans bC.repr.map_zero.symm)
      exact hc_ne (congr_arg Subtype.val hc0)
    rcases hex_i with ⟨i, hi⟩
    let φ : GroundSpace1DOpenQ h 3 →ₗ[ℂ] ℂ :=
      bC.coord i ∘ₗ LinearMap.snd ℂ _ C ∘ₗ (Submodule.prodEquivOfIsCompl _ C hC).symm.toLinearMap
    have hφ_c : φ c ≠ 0 := by
      have hpr : (Submodule.prodEquivOfIsCompl _ C hC).symm c = (0, ⟨c, hc_mem⟩) :=
        (Submodule.prodEquivOfIsCompl _ C hC).injective (by rw [LinearEquiv.apply_symm_apply]; simp)
      change bC.coord i ((LinearMap.snd ℂ _ C) ((Submodule.prodEquivOfIsCompl _ C hC).symm c)) ≠ 0
      rw [hpr, LinearMap.snd_apply, Module.Basis.coord_apply]; exact hi
    have hφ_rng : ∀ Ψ : GroundSpace1DOpenQ h 4, φ (contractR4 Ψ) = 0 := fun Ψ => by
      have hpr : (Submodule.prodEquivOfIsCompl _ C hC).symm (contractR4 Ψ) =
          (⟨contractR4 Ψ, ⟨Ψ, rfl⟩⟩, 0) :=
        (Submodule.prodEquivOfIsCompl _ C hC).injective (by rw [LinearEquiv.apply_symm_apply]; simp)
      change bC.coord i ((LinearMap.snd ℂ _ C) ((Submodule.prodEquivOfIsCompl _ C hC).symm (contractR4 Ψ))) = 0
      rw [hpr, LinearMap.snd_apply, map_zero]
    obtain ⟨v, hv⟩ := exists_quadAlg_rep_of_dual h φ
    have hv_nmem : v ∉ QuadIdeal R 3 := fun hm =>
      hφ_c (by rw [hv c]; exact dotProduct_eq_zero_of_mem_quadIdeal h hm c.2)
    have hmul_mem : mulRQ z v ∈ QuadIdeal R 4 := by
      by_contra hnm
      obtain ⟨Ψ, hΨ, hdot⟩ := exists_groundState_dot_ne_zero h hnm
      apply hdot
      have hpair : mulRQ z v ⬝ᵥ Ψ = v ⬝ᵥ (contractR4 ⟨Ψ, hΨ⟩).val := by
        let e4 : (Fin 3 → Fin d) × Fin d ≃ (Fin 4 → Fin d) :=
          { toFun := fun p => Fin.snoc p.1 p.2, invFun := fun s => (Fin.init s, s 3)
            left_inv := fun ⟨u, e⟩ => Prod.ext (by ext k; fin_cases k <;> rfl) (by rfl)
            right_inv := fun s => Fin.snoc_init_self s }
        rw [dotProduct, dotProduct, ← Fintype.sum_equiv e4 _ _ (fun _ => rfl), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [e4, Equiv.coe_fn_mk, mulRQ, LinearMap.coe_mk, AddHom.coe_mk, contractR4, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        have hinit : Fin.init (Fin.snoc (α := fun _ => Fin d) s e) = s := by funext k; fin_cases k <;> rfl
        have hlast : Fin.snoc (α := fun _ => Fin d) s e (Fin.last 3) = e := Fin.snoc_last (α := fun _ => Fin d) e s
        rw [hinit, hlast]; ring
      rw [hpair, ← hv (contractR4 ⟨Ψ, hΨ⟩), hφ_rng ⟨Ψ, hΨ⟩]
    have hq0 : algMulR R 3 z ((QuadIdeal R 3).mkQ v) = 0 := by
      rw [algMulR_mkQ]; exact (Submodule.Quotient.mk_eq_zero _).mpr hmul_mem
    have hv0 : (QuadIdeal R 3).mkQ v = 0 := hz (by rw [hq0, map_zero])
    exact hv_nmem ((Submodule.Quotient.mk_eq_zero _).mp hv0)
  -- Step 2: `rZ Φ (b, c) := ∑ e, z e * Φ ![b, c, e]` satisfies `sliceSpanR3 h ≤ range rZ`!
  let rZ : GroundSpace1DOpenQ h 3 →ₗ[ℂ] TwoQudit d :=
    { toFun := fun Φ p => ∑ e : Fin d, z e * Φ.val ![p.1, p.2, e]
      map_add' := fun _ _ => by ext ⟨b, c⟩; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by ext ⟨b, c⟩; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring }
  have hle : sliceSpanR3 h ≤ LinearMap.range rZ := by
    rw [sliceSpanR3, Submodule.span_le]
    rintro _ ⟨Φ, hΦ, a, rfl⟩
    obtain ⟨Ψ, hΨ⟩ := hsurj ⟨Φ, hΦ⟩
    refine ⟨⟨fun t => Ψ.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ.2 a⟩, ?_⟩
    ext ⟨b, c⟩
    have h1 := congr_fun (congr_arg Subtype.val hΨ) ![a, b, c]
    simp only [rZ, contractR4, LinearMap.coe_mk, AddHom.coe_mk] at h1 ⊢
    rw [← h1]
    refine Finset.sum_congr rfl fun e _ => ?_
    exact congr_arg (fun u => z e * Ψ.val u) (by funext k; fin_cases k <;> rfl)
  exact (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le rZ)

/-- **Universal Surjective-Contraction Sub-Kernel Collapse (Left Side — ALL `d ≥ 1`, ALL ranks)**:
    If `algMulL (rowSpaceQ h) 3 w : A_3 → A_4` is injective for some `w : Qudit d`, then
    `dim (sliceSpanL3 h) ≤ dim (GroundSpace1DOpenQ h 3)`! -/
theorem finrank_sliceSpanL3_le_of_algMulL_inj {d : ℕ} (h : TwoQuditOp d) (w : Qudit d)
    (hw : Function.Injective (algMulL (rowSpaceQ h) 3 w)) :
    Module.finrank ℂ (sliceSpanL3 h) ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3) := by
  classical
  let R := rowSpaceQ h
  let contractL4 : GroundSpace1DOpenQ h 4 →ₗ[ℂ] GroundSpace1DOpenQ h 3 :=
    { toFun := fun Ψ => ⟨fun s => ∑ a : Fin d, w a * Ψ.val (Fin.cons a s), by
        have heq : (fun s : Fin 3 → Fin d => ∑ a : Fin d, w a * Ψ.val (Fin.cons a s)) =
            ∑ a : Fin d, w a • (fun s : Fin 3 → Fin d => Ψ.val (Fin.cons a s)) := by
          ext s; simp [Finset.sum_apply]
        rw [heq]; exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (cons_mem_groundSpace1DOpenQ Ψ.2 a)⟩
      map_add' := fun _ _ => by apply Subtype.ext; ext s; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by apply Subtype.ext; ext s; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring }
  have hsurj : Function.Surjective contractL4 := by
    rw [← LinearMap.range_eq_top]; by_contra hne
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range contractL4)
    have hC_ne : C ≠ ⊥ := fun hb => hne (by
      have htop := hC.sup_eq_top; rw [hb, sup_bot_eq] at htop; exact htop)
    obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
    let C' : Submodule ℂ (QState d (Fin 3)) := C.map (GroundSpace1DOpenQ h 3).subtype
    let eC : C ≃ₗ[ℂ] C' := Submodule.equivMapOfInjective (GroundSpace1DOpenQ h 3).subtype Subtype.val_injective C
    let bC : Module.Basis (Fin (Module.finrank ℂ C')) ℂ C := (Module.finBasis ℂ C').map eC.symm
    have hex_i : ∃ i, bC.repr ⟨c, hc_mem⟩ i ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : bC.repr ⟨c, hc_mem⟩ = 0 := Finsupp.ext fun i => hall i
      have hc0 : (⟨c, hc_mem⟩ : C) = 0 := bC.repr.injective (h0.trans bC.repr.map_zero.symm)
      exact hc_ne (congr_arg Subtype.val hc0)
    rcases hex_i with ⟨i, hi⟩
    let φ : GroundSpace1DOpenQ h 3 →ₗ[ℂ] ℂ :=
      bC.coord i ∘ₗ LinearMap.snd ℂ _ C ∘ₗ (Submodule.prodEquivOfIsCompl _ C hC).symm.toLinearMap
    have hφ_c : φ c ≠ 0 := by
      have hpr : (Submodule.prodEquivOfIsCompl _ C hC).symm c = (0, ⟨c, hc_mem⟩) :=
        (Submodule.prodEquivOfIsCompl _ C hC).injective (by rw [LinearEquiv.apply_symm_apply]; simp)
      change bC.coord i ((LinearMap.snd ℂ _ C) ((Submodule.prodEquivOfIsCompl _ C hC).symm c)) ≠ 0
      rw [hpr, LinearMap.snd_apply, Module.Basis.coord_apply]; exact hi
    have hφ_rng : ∀ Ψ : GroundSpace1DOpenQ h 4, φ (contractL4 Ψ) = 0 := fun Ψ => by
      have hpr : (Submodule.prodEquivOfIsCompl _ C hC).symm (contractL4 Ψ) =
          (⟨contractL4 Ψ, ⟨Ψ, rfl⟩⟩, 0) :=
        (Submodule.prodEquivOfIsCompl _ C hC).injective (by rw [LinearEquiv.apply_symm_apply]; simp)
      change bC.coord i ((LinearMap.snd ℂ _ C) ((Submodule.prodEquivOfIsCompl _ C hC).symm (contractL4 Ψ))) = 0
      rw [hpr, LinearMap.snd_apply, map_zero]
    obtain ⟨v, hv⟩ := exists_quadAlg_rep_of_dual h φ
    have hv_nmem : v ∉ QuadIdeal R 3 := fun hm =>
      hφ_c (by rw [hv c]; exact dotProduct_eq_zero_of_mem_quadIdeal h hm c.2)
    have hmul_mem : mulLQ w v ∈ QuadIdeal R 4 := by
      by_contra hnm
      obtain ⟨Ψ, hΨ, hdot⟩ := exists_groundState_dot_ne_zero h hnm
      apply hdot
      have hpair : mulLQ w v ⬝ᵥ Ψ = v ⬝ᵥ (contractL4 ⟨Ψ, hΨ⟩).val := by
        let e4 : Fin d × (Fin 3 → Fin d) ≃ (Fin 4 → Fin d) :=
          { toFun := fun p => Fin.cons p.1 p.2, invFun := fun s => (s 0, Fin.tail s)
            left_inv := fun ⟨_, _⟩ => by ext <;> simp
            right_inv := fun s => Fin.cons_self_tail s }
        rw [dotProduct, dotProduct, ← Fintype.sum_equiv e4 _ _ (fun _ => rfl), Fintype.sum_prod_type,
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [e4, Equiv.coe_fn_mk, mulLQ, LinearMap.coe_mk, AddHom.coe_mk, contractL4,
          Fin.cons_zero, Fin.tail_cons, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hpair, ← hv (contractL4 ⟨Ψ, hΨ⟩), hφ_rng ⟨Ψ, hΨ⟩]
    have hq0 : algMulL R 3 w ((QuadIdeal R 3).mkQ v) = 0 := by
      rw [algMulL_mkQ]; exact (Submodule.Quotient.mk_eq_zero _).mpr hmul_mem
    have hv0 : (QuadIdeal R 3).mkQ v = 0 := hw (by rw [hq0, map_zero])
    exact hv_nmem ((Submodule.Quotient.mk_eq_zero _).mp hv0)
  let lW : GroundSpace1DOpenQ h 3 →ₗ[ℂ] TwoQudit d :=
    { toFun := fun Φ p => ∑ a : Fin d, w a * Φ.val ![a, p.1, p.2]
      map_add' := fun _ _ => by ext ⟨b, c⟩; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by ext ⟨b, c⟩; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring }
  have hle : sliceSpanL3 h ≤ LinearMap.range lW := by
    rw [sliceSpanL3, Submodule.span_le]
    rintro _ ⟨Φ, hΦ, c, rfl⟩
    obtain ⟨Ψ, hΨ⟩ := hsurj ⟨Φ, hΦ⟩
    refine ⟨⟨fun t => Ψ.val (Fin.snoc t c), snoc_mem_groundSpace1DOpenQ Ψ.2 c⟩, ?_⟩
    ext ⟨a', b'⟩
    have h1 := congr_fun (congr_arg Subtype.val hΨ) ![a', b', c]
    simp only [lW, contractL4, LinearMap.coe_mk, AddHom.coe_mk] at h1 ⊢
    rw [← h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact congr_arg (fun u => w a * Ψ.val u) (by funext k; fin_cases k <;> rfl)
  exact (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le lW)

/-- **Universal All-`d` Injective-Contraction Cutoff at `g_3 ≤ 3`**:
    For EVERY `d ≥ 1` and EVERY `h : TwoQuditOp d` (of ANY rank!) with `dim G_3(h) ≤ 3`, if
    either `algMulL 3 w` or `algMulR 3 z` is injective for some vector, then
    `IsFF1DOpenQ h 6 → ∀ L, IsFF1DOpenQ h L`! -/
theorem cutoff_1d_open_g3_three_of_inj {d : ℕ} (h : TwoQuditOp d)
    (hg3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 3)
    (hinj : (∃ w : Qudit d, Function.Injective (algMulL (rowSpaceQ h) 3 w)) ∨
            (∃ z : Qudit d, Function.Injective (algMulR (rowSpaceQ h) 3 z)))
    (h6 : IsFF1DOpenQ h 6) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  rcases hinj with ⟨w, hw⟩ | ⟨z, hz⟩
  · exact sliceSpanL3_dim_le_three_ff h ((finrank_sliceSpanL3_le_of_algMulL_inj h w hw).trans hg3) h6
  · exact sliceSpanR3_dim_le_three_ff h ((finrank_sliceSpanR3_le_of_algMulR_inj h z hz).trans hg3) h6

end SegreAndSubKernel

/-! ### Part 3: Bridge B4 — Exact Koszul Degree-3 Duality, Submultiplicativity & Koszul Obstruction -/

section KoszulBridge

/-- The Koszul dual two-qudit interaction `A_h^!`: the canonical PSD interaction whose kernel
    is `rowSpaceQ h` (so its quadratic algebra is `T(ℂ^d) / ⟨opKerQ h⟩`). -/
noncomputable def koszulDualOp {d : ℕ} (h : TwoQuditOp d) : TwoQuditOp d :=
  opOfSubspace (rowSpaceQ h)

lemma koszulDualOp_posSemidef {d : ℕ} (h : TwoQuditOp d) :
    (koszulDualOp h).PosSemidef :=
  opOfSubspace_posSemidef _

lemma opKerQ_koszulDualOp {d : ℕ} (h : TwoQuditOp d) :
    opKerQ (koszulDualOp h) = rowSpaceQ h :=
  opKerQ_opOfSubspace _

/-- **Universal Exact Koszul Degree-3 Identity (ALL `d ≥ 1`, ALL ranks)**:
    For EVERY `h : TwoQuditOp d`,
    `dim G_3(h) + 2 * d * rank(h) = d^3 + dim G_3(koszulDualOp h)`! -/
theorem finrank_g3_add_two_mul_rank_eq_cube_add_dual {d : ℕ} (h : TwoQuditOp d) :
    Module.finrank ℂ (GroundSpace1DOpenQ h 3) + 2 * d * Module.finrank ℂ (rowSpaceQ h) =
      d ^ 3 + Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp h) 3) := by
  classical
  let R := rowSpaceQ h
  let I0 : Submodule ℂ (QState d (Fin 3)) :=
    { carrier := { ψ | ∀ c : Fin d, (fun p : Fin d × Fin d => ψ ![p.1, p.2, c]) ∈ R }
      add_mem' := fun {ψ₁ ψ₂} h1 h2 c => R.add_mem (h1 c) (h2 c)
      zero_mem' := fun _ => R.zero_mem
      smul_mem' := fun α {ψ} h1 c => R.smul_mem α (h1 c) }
  let I1 : Submodule ℂ (QState d (Fin 3)) :=
    { carrier := { ψ | ∀ a : Fin d, (fun p : Fin d × Fin d => ψ ![a, p.1, p.2]) ∈ R }
      add_mem' := fun {ψ₁ ψ₂} h1 h2 a => R.add_mem (h1 a) (h2 a)
      zero_mem' := fun _ => R.zero_mem
      smul_mem' := fun α {ψ} h1 a => R.smul_mem α (h1 a) }
  -- Step 1: `I0 ⊔ I1 = QuadIdeal R 3`!
  have hsup : I0 ⊔ I1 = QuadIdeal R 3 := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · intro ψ hψ
        have hexp : ψ = ∑ c : Fin d, embedRelQ (0 : Fin 3) (by decide) ![c, c, c]
            (fun p : Fin d × Fin d => ψ ![p.1, p.2, c]) := by
          ext s
          simp only [Finset.sum_apply, embedRelQ]
          rw [Finset.sum_eq_single (s 2)]
          · have hcond : ∀ k : Fin 3, k ≠ 0 → k ≠ ⟨(0 : Fin 3).val + 1, by decide⟩ → s k = (![s 2, s 2, s 2] : Fin 3 → Fin d) k := by
              intro k hk0 hk1; fin_cases k; exact absurd rfl hk0; exact absurd rfl hk1; rfl
            split_ifs
            exact congr_arg ψ (by funext k; fin_cases k <;> rfl)
          · intro c _ hc
            split_ifs with hc'
            · exact absurd (hc' 2 (by decide) (by decide)) hc.symm
            · rfl
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hexp]
        exact Submodule.sum_mem _ fun c _ => Submodule.subset_span ⟨0, by decide, ![c, c, c], _, hψ c, rfl⟩
      · intro ψ hψ
        have hexp : ψ = ∑ a : Fin d, embedRelQ (1 : Fin 3) (by decide) ![a, a, a]
            (fun p : Fin d × Fin d => ψ ![a, p.1, p.2]) := by
          ext s
          simp only [Finset.sum_apply, embedRelQ]
          rw [Finset.sum_eq_single (s 0)]
          · have hcond : ∀ k : Fin 3, k ≠ 1 → k ≠ ⟨(1 : Fin 3).val + 1, by decide⟩ → s k = (![s 0, s 0, s 0] : Fin 3 → Fin d) k := by
              intro k hk1 hk2; fin_cases k; rfl; exact absurd rfl hk1; exact absurd rfl hk2
            split_ifs
            exact congr_arg ψ (by funext k; fin_cases k <;> rfl)
          · intro a _ ha
            split_ifs with hc'
            · exact absurd (hc' 0 (by decide) (by decide)) ha.symm
            · rfl
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hexp]
        exact Submodule.sum_mem _ fun a _ => Submodule.subset_span ⟨1, by decide, ![a, a, a], _, hψ a, rfl⟩
    · rw [QuadIdeal, Submodule.span_le]
      rintro _ ⟨i, hi, t, r, hr, rfl⟩
      fin_cases i
      · refine Submodule.mem_sup_left fun c => ?_
        by_cases hc : c = t 2
        · convert hr using 1; ext ⟨a, b⟩; simp only [embedRelQ]
          split_ifs with hc'
          · rfl
          · exfalso; apply hc'; intro k hk0 hk1; fin_cases k
            · exact absurd rfl hk0
            · exact absurd rfl hk1
            · exact hc
        · convert R.zero_mem using 1; ext ⟨a, b⟩; simp only [embedRelQ, Pi.zero_apply]
          split_ifs with hc'
          · exfalso; exact hc (hc' 2 (by decide) (fun e => by have := congr_arg Fin.val e; simp at this))
          · rfl
      · refine Submodule.mem_sup_right fun a => ?_
        by_cases ha : a = t 0
        · convert hr using 1; ext ⟨b, c⟩; simp only [embedRelQ]
          split_ifs with hc'
          · rfl
          · exfalso; apply hc'; intro k hk1 hk2; fin_cases k
            · exact ha
            · exact absurd rfl hk1
            · exact absurd rfl hk2
        · convert R.zero_mem using 1; ext ⟨b, c⟩; simp only [embedRelQ, Pi.zero_apply]
          split_ifs with hc'
          · exfalso; exact ha (hc' 0 (by decide) (fun e => by have := congr_arg Fin.val e; simp at this))
          · rfl
      · exact absurd hi (by decide)
  -- Step 2: `I0 ⊓ I1 = GroundSpace1DOpenQ (koszulDualOp h) 3`!
  have hinf : I0 ⊓ I1 = GroundSpace1DOpenQ (koszulDualOp h) 3 := by
    ext ψ; constructor
    · rintro ⟨h0, h1⟩ i hi
      have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
      rw [applyTwoSiteQ_eq_zero_iff (koszulDualOp h) hne, opKerQ_koszulDualOp]
      intro t; fin_cases i
      · convert h0 (t 2) using 1; ext ⟨a, b⟩; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
      · convert h1 (t 0) using 1; ext ⟨b, c⟩; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
      · exact absurd hi (by decide)
    · intro hψ; constructor
      · intro c
        have hsat := (applyTwoSiteQ_eq_zero_iff (koszulDualOp h) (by decide : (0 : Fin 3) ≠ ⟨1, by decide⟩) ψ).mp
          (hψ 0 (by decide)) ![c, c, c]
        rw [opKerQ_koszulDualOp] at hsat
        convert hsat using 1; ext ⟨a, b⟩; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
      · intro a
        have hsat := (applyTwoSiteQ_eq_zero_iff (koszulDualOp h) (by decide : (1 : Fin 3) ≠ ⟨2, by decide⟩) ψ).mp
          (hψ 1 (by decide)) ![a, a, a]
        rw [opKerQ_koszulDualOp] at hsat
        convert hsat using 1; ext ⟨b, c⟩; simp only [sliceQ]; congr 1; funext k; fin_cases k <;> simp [setTwoQ]
  -- Step 3: `finrank I0 = d * finrank R` and `finrank I1 = d * finrank R`!
  let e0 : I0 ≃ₗ[ℂ] (Fin d → R) :=
    { toFun := fun ψ c => ⟨fun p => ψ.val ![p.1, p.2, c], ψ.2 c⟩
      invFun := fun f => ⟨fun s => (f (s 2)).val (s 0, s 1), fun c => (f c).2⟩
      left_inv := fun ψ => by apply Subtype.ext; ext s; exact congr_arg ψ.val (by funext k; fin_cases k <;> rfl)
      right_inv := fun f => by ext c ⟨a, b⟩; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e1 : I1 ≃ₗ[ℂ] (Fin d → R) :=
    { toFun := fun ψ a => ⟨fun p => ψ.val ![a, p.1, p.2], ψ.2 a⟩
      invFun := fun f => ⟨fun s => (f (s 0)).val (s 1, s 2), fun a => (f a).2⟩
      left_inv := fun ψ => by apply Subtype.ext; ext s; exact congr_arg ψ.val (by funext k; fin_cases k <;> rfl)
      right_inv := fun f => by ext a ⟨b, c⟩; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hdim0 : Module.finrank ℂ I0 = d * Module.finrank ℂ R := by
    rw [e0.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hdim1 : Module.finrank ℂ I1 = d * Module.finrank ℂ R := by
    rw [e1.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq I0 I1
  rw [hsup, hinf, hdim0, hdim1] at hsum
  have hquot := Submodule.finrank_quotient_add_finrank (QuadIdeal R 3)
  have htot : Module.finrank ℂ (QState d (Fin 3)) = d ^ 3 := by
    simp [QState, Fintype.card_pi, pow_succ]
  rw [htot] at hquot
  have hg3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = Module.finrank ℂ (QuadAlg R 3) :=
    finrank_groundSpace1DOpenQ_eq_finrank_quadAlg h 3
  change Module.finrank ℂ (QuadAlg R 3) + Module.finrank ℂ (QuadIdeal R 3) = d ^ 3 at hquot
  have h2d : d * Module.finrank ℂ R + d * Module.finrank ℂ R = 2 * d * Module.finrank ℂ R := by ring
  dsimp only [R] at hsum h2d hquot hg3
  omega

/-- **Bridge B4 (Exact Qutrit Rank-4 Degree-3 Duality)**:
    For every `h : TwoQuditOp 3` with `dim opKerQ h = 5` (i.e. `rank h = 4`),
    `finrank (GroundSpace1DOpenQ h 3) = 3 + finrank (GroundSpace1DOpenQ (koszulDualOp h) 3)`. -/
theorem finrank_g3_eq_three_add_dual (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 5) :
    Module.finrank ℂ (GroundSpace1DOpenQ h 3) =
      3 + Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp h) 3) := by
  have hrank : Module.finrank ℂ (rowSpaceQ h) = 4 := by
    have hsum := finrank_opKerQ_add_rowSpaceQ h; omega
  have h3 := finrank_g3_add_two_mul_rank_eq_cube_add_dual h
  rw [hrank] at h3; omega

/-- **Universal Submultiplicativity of 1D Open Ground-Space Dimensions (ALL `d, h, a, b`)**:
    `dim G_{a + b}(h) ≤ dim G_a(h) * dim G_b(h)`! -/
theorem finrank_groundSpace1DOpenQ_add_le {d : ℕ} (h : TwoQuditOp d) (a b : ℕ) :
    Module.finrank ℂ (GroundSpace1DOpenQ h (a + b)) ≤
      Module.finrank ℂ (GroundSpace1DOpenQ h a) * Module.finrank ℂ (GroundSpace1DOpenQ h b) := by
  classical
  let Ga := GroundSpace1DOpenQ h a
  let Gb := GroundSpace1DOpenQ h b
  let bA := Module.finBasis ℂ Ga
  let bB := Module.finBasis ℂ Gb
  obtain ⟨Ga', hGa'⟩ := Submodule.exists_isCompl Ga
  let projA : QState d (Fin a) →ₗ[ℂ] Ga :=
    LinearMap.fst ℂ Ga Ga' ∘ₗ (Submodule.prodEquivOfIsCompl Ga Ga' hGa').symm.toLinearMap
  have hprojA_id : ∀ u ∈ Ga, (projA u : QState d (Fin a)) = u := fun u hu => by
    have h1 : (Submodule.prodEquivOfIsCompl Ga Ga' hGa').symm u = (⟨u, hu⟩, 0) :=
      (Submodule.prodEquivOfIsCompl Ga Ga' hGa').injective (by rw [LinearEquiv.apply_symm_apply]; simp)
    change ((LinearMap.fst ℂ Ga Ga') ((Submodule.prodEquivOfIsCompl Ga Ga' hGa').symm u) : QState d (Fin a)) = u
    rw [h1, LinearMap.fst_apply]
  let fA (i : Fin (Module.finrank ℂ Ga)) (s : Fin a → Fin d) : ℂ :=
    bA.coord i (projA (Pi.single s 1))
  let join (s : Fin a → Fin d) (t : Fin b → Fin d) : Fin (a + b) → Fin d := fun k =>
    if hk : k.val < a then s ⟨k.val, hk⟩ else t ⟨k.val - a, by omega⟩
  have hleft_mem : ∀ (Ψ : GroundSpace1DOpenQ h (a + b)) (t : Fin b → Fin d),
      (fun s : Fin a → Fin d => Ψ.val (join s t)) ∈ Ga := fun Ψ t => by
    by_cases hd : 0 < d
    · have h1 := window_mem_groundSpace1DOpenQ (off := 0) (len := a) (by omega : 0 + a ≤ a + b) Ψ.2
        (fun k => if hk : k.val < a then ⟨0, hd⟩ else t ⟨k.val - a, by omega⟩)
      convert h1 using 1; ext s; apply congr_arg Ψ.val; funext k
      by_cases hk : k.val < a
      · simp [join, hk]
      · simp [join, hk]
    · have hd0 : d = 0 := by omega
      subst hd0
      by_cases ha : a = 0
      · subst ha; intro i; exact Fin.elim0 i
      · have hz : (fun s : Fin a → Fin 0 => Ψ.val (join s t)) = 0 := by
          ext s; exact Fin.elim0 (s ⟨0, by omega⟩)
        rw [hz]; exact Ga.zero_mem
  have hright_mem : ∀ (Ψ : GroundSpace1DOpenQ h (a + b)) (s : Fin a → Fin d),
      (fun t : Fin b → Fin d => Ψ.val (join s t)) ∈ Gb := fun Ψ s => by
    by_cases hd : 0 < d
    · have h1 := window_mem_groundSpace1DOpenQ (off := a) (len := b) (by omega : a + b ≤ a + b) Ψ.2
        (fun k => if hk : k.val < a then s ⟨k.val, hk⟩ else ⟨0, hd⟩)
      convert h1 using 1; ext t; apply congr_arg Ψ.val; funext k
      by_cases hk : k.val < a
      · simp [join, hk]
      · have hin : a ≤ k.val ∧ k.val < a + b := ⟨by omega, k.isLt⟩
        simp [join, hk, hin]
    · have hd0 : d = 0 := by omega
      subst hd0
      by_cases hb : b = 0
      · subst hb; intro i; exact Fin.elim0 i
      · have hz : (fun t : Fin b → Fin 0 => Ψ.val (join s t)) = 0 := by
          ext t; exact Fin.elim0 (t ⟨0, by omega⟩)
        rw [hz]; exact Gb.zero_mem
  have hcoeff_mem : ∀ (Ψ : GroundSpace1DOpenQ h (a + b)) (i : Fin (Module.finrank ℂ Ga)),
      (fun t : Fin b → Fin d => bA.repr ⟨fun s => Ψ.val (join s t), hleft_mem Ψ t⟩ i) ∈ Gb := fun Ψ i => by
    have heq : (fun t : Fin b → Fin d => bA.repr ⟨fun s => Ψ.val (join s t), hleft_mem Ψ t⟩ i) =
        ∑ s : Fin a → Fin d, fA i s • (fun t : Fin b → Fin d => Ψ.val (join s t)) := by
      ext t
      have hexp : (fun s : Fin a → Fin d => Ψ.val (join s t)) =
          ∑ s : Fin a → Fin d, Ψ.val (join s t) • Pi.single s (1 : ℂ) := by
        ext s'; simp [Finset.sum_apply, Pi.single_apply]
      have hlin : bA.coord i (projA (fun s => Ψ.val (join s t))) =
          ∑ s : Fin a → Fin d, fA i s * Ψ.val (join s t) := by
        conv_lhs => rw [hexp, map_sum, map_sum]
        refine Finset.sum_congr rfl fun s _ => by simp [fA, mul_comm]
      have hpx : projA (fun s => Ψ.val (join s t)) = ⟨fun s => Ψ.val (join s t), hleft_mem Ψ t⟩ :=
        Subtype.ext (hprojA_id _ (hleft_mem Ψ t))
      rw [hpx, Module.Basis.coord_apply] at hlin
      simpa [Finset.sum_apply] using hlin
    rw [heq]; exact Submodule.sum_mem _ fun s _ => Gb.smul_mem _ (hright_mem Ψ s)
  let coord : GroundSpace1DOpenQ h (a + b) →ₗ[ℂ] (Fin (Module.finrank ℂ Ga) × Fin (Module.finrank ℂ Gb) → ℂ) :=
    { toFun := fun Ψ ij => bB.repr ⟨_, hcoeff_mem Ψ ij.1⟩ ij.2
      map_add' := fun Ψ₁ Ψ₂ => by
        ext ⟨i, j⟩
        have h1 : (⟨_, hcoeff_mem (Ψ₁ + Ψ₂) i⟩ : Gb) = ⟨_, hcoeff_mem Ψ₁ i⟩ + ⟨_, hcoeff_mem Ψ₂ i⟩ := by
          apply Subtype.ext; ext t
          have h2 : (⟨fun s => (Ψ₁ + Ψ₂).val (join s t), hleft_mem (Ψ₁ + Ψ₂) t⟩ : Ga) =
              ⟨fun s => Ψ₁.val (join s t), hleft_mem Ψ₁ t⟩ + ⟨fun s => Ψ₂.val (join s t), hleft_mem Ψ₂ t⟩ := by
            apply Subtype.ext; rfl
          change bA.repr _ i = bA.repr _ i + bA.repr _ i; rw [h2, map_add]; rfl
        change bB.repr _ j = bB.repr _ j + bB.repr _ j; rw [h1, map_add]; rfl
      map_smul' := fun α Ψ => by
        ext ⟨i, j⟩
        have h1 : (⟨_, hcoeff_mem (α • Ψ) i⟩ : Gb) = α • ⟨_, hcoeff_mem Ψ i⟩ := by
          apply Subtype.ext; ext t
          have h2 : (⟨fun s => (α • Ψ).val (join s t), hleft_mem (α • Ψ) t⟩ : Ga) =
              α • ⟨fun s => Ψ.val (join s t), hleft_mem Ψ t⟩ := by apply Subtype.ext; rfl
          change bA.repr _ i = α * bA.repr _ i; rw [h2, map_smul]; rfl
        change bB.repr _ j = α * bB.repr _ j; rw [h1, map_smul]; rfl }
  have hcoord_inj : Function.Injective coord := by
    rw [injective_iff_map_eq_zero]; intro Ψ h0
    apply Subtype.ext; ext u
    let s : Fin a → Fin d := fun k => u ⟨k.val, by omega⟩
    let t : Fin b → Fin d := fun k => u ⟨a + k.val, by omega⟩
    have hjoin : join s t = u := by
      funext k; simp only [join, s, t]; split_ifs with hk
      · rfl
      · congr 1; apply Fin.ext; dsimp only; omega
    have hci : ∀ i : Fin (Module.finrank ℂ Ga), bA.repr ⟨fun s' => Ψ.val (join s' t), hleft_mem Ψ t⟩ i = 0 := fun i => by
      have hB0 : bB.repr ⟨_, hcoeff_mem Ψ i⟩ = 0 := by ext j; exact congr_fun h0 (i, j)
      have hval0 : (⟨_, hcoeff_mem Ψ i⟩ : Gb) = 0 := bB.repr.injective (by simpa using hB0)
      exact congr_fun (congr_arg Subtype.val hval0) t
    have hA0 : (⟨fun s' => Ψ.val (join s' t), hleft_mem Ψ t⟩ : Ga) = 0 :=
      bA.repr.injective (by ext i; simpa using hci i)
    rw [← hjoin]; exact congr_fun (congr_arg Subtype.val hA0) s
  have hle := LinearMap.finrank_le_finrank_of_injective hcoord_inj
  simpa [Ga, Gb, Fintype.card_prod] using hle

/-- Koszul Hilbert-series identity up to degree `N`: `H_A(t) H_{A^!}(-t) ≡ 1 (mod t^{N+1})`. -/
def KoszulHilbertUpTo {d : ℕ} (h : TwoQuditOp d) (N : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ N →
    ∑ i ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ i *
      (Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp h) i) : ℤ) *
      (Module.finrank ℂ (GroundSpace1DOpenQ h (k - i)) : ℤ) = 0

/-- **Bridge B4 (No Finite-Dim Koszul `d = 3, r = 4` Algebra of Degree `≤ 3`)**:
    No qutrit interaction `h` with `dim opKerQ h = 5` and `¬ IsFF1DOpenQ h 4` can satisfy the
    Koszul Hilbert-series identity through degree `5`. -/
theorem no_koszul_deg_le_three_r4 (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 5)
    (h4 : ¬ IsFF1DOpenQ h 4)
    (hkos : KoszulHilbertUpTo h 5) : False := by
  let g (n : ℕ) : ℕ := Module.finrank ℂ (GroundSpace1DOpenQ h n)
  let d' (n : ℕ) : ℕ := Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp h) n)
  have hg0 : g 0 = 1 := finrank_groundSpace1DOpenQ_zero h
  have hg1 : g 1 = 3 := finrank_groundSpace1DOpenQ_one h
  have hg2 : g 2 = 5 := by rw [show g 2 = Module.finrank ℂ (opKerQ h) from finrank_groundSpace1DOpenQ_two_eq_opKerQ h, hdimK]
  have hg4 : g 4 = 0 := by
    by_contra hne; exact h4 ((isFF1DOpenQ_iff_finrank_pos h 4).mpr (Nat.pos_of_ne_zero hne))
  have hg5 : g 5 = 0 := by
    by_contra hne
    exact h4 (isFF1DOpenQ_mono (by decide : 4 ≤ 5) ((isFF1DOpenQ_iff_finrank_pos h 5).mpr (Nat.pos_of_ne_zero hne)))
  have hd0 : d' 0 = 1 := finrank_groundSpace1DOpenQ_zero (koszulDualOp h)
  have hd1 : d' 1 = 3 := finrank_groundSpace1DOpenQ_one (koszulDualOp h)
  have hd2 : d' 2 = 4 := by
    have hsum := finrank_opKerQ_add_rowSpaceQ h
    rw [show d' 2 = Module.finrank ℂ (opKerQ (koszulDualOp h)) from finrank_groundSpace1DOpenQ_two_eq_opKerQ _,
      opKerQ_koszulDualOp]
    omega
  have hd3 : g 3 = 3 + d' 3 := finrank_g3_eq_three_add_dual h hdimK
  have hd4_le : d' 4 ≤ 3 * d' 3 := by
    have := finrank_groundSpace1DOpenQ_add_le (koszulDualOp h) 1 3
    rw [show (1 : ℕ) + 3 = 4 from rfl, finrank_groundSpace1DOpenQ_one] at this; exact this
  have hd5_le : d' 5 ≤ 3 * d' 4 := by
    have := finrank_groundSpace1DOpenQ_add_le (koszulDualOp h) 1 4
    rw [show (1 : ℕ) + 4 = 5 from rfl, finrank_groundSpace1DOpenQ_one] at this; exact this
  have hk4 := hkos 4 (by decide) (by decide)
  have hk5 := hkos 5 (by decide) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hk4 hk5
  change (((((((0 : ℤ) + (-1)^0 * (d' 0 : ℤ) * (g 4 : ℤ)) + (-1)^1 * (d' 1 : ℤ) * (g 3 : ℤ)) +
    (-1)^2 * (d' 2 : ℤ) * (g 2 : ℤ)) + (-1)^3 * (d' 3 : ℤ) * (g 1 : ℤ)) +
    (-1)^4 * (d' 4 : ℤ) * (g 0 : ℤ)) : ℤ) = 0 at hk4
  change ((((((((0 : ℤ) + (-1)^0 * (d' 0 : ℤ) * (g 5 : ℤ)) + (-1)^1 * (d' 1 : ℤ) * (g 4 : ℤ)) +
    (-1)^2 * (d' 2 : ℤ) * (g 3 : ℤ)) + (-1)^3 * (d' 3 : ℤ) * (g 2 : ℤ)) +
    (-1)^4 * (d' 4 : ℤ) * (g 1 : ℤ)) + (-1)^5 * (d' 5 : ℤ) * (g 0 : ℤ)) : ℤ) = 0 at hk5
  norm_num [hg0, hg1, hg2, hg4, hg5, hd0, hd1, hd2] at hk4 hk5
  omega

/-- **Bridge B4 (No Finite-Dim Koszul `d = 3, r = 4` Algebra of Degree `≤ 4`)**:
    No qutrit interaction `h` with `dim opKerQ h = 5` and `¬ IsFF1DOpenQ h 5` can satisfy the
    Koszul Hilbert-series identity through degree `7`! -/
theorem no_koszul_deg_four_r4 (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 5)
    (h5 : ¬ IsFF1DOpenQ h 5)
    (hkos : KoszulHilbertUpTo h 7) : False := by
  let g (n : ℕ) : ℕ := Module.finrank ℂ (GroundSpace1DOpenQ h n)
  let d' (n : ℕ) : ℕ := Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp h) n)
  have hg0 : g 0 = 1 := finrank_groundSpace1DOpenQ_zero h
  have hg1 : g 1 = 3 := finrank_groundSpace1DOpenQ_one h
  have hg2 : g 2 = 5 := by rw [show g 2 = Module.finrank ℂ (opKerQ h) from finrank_groundSpace1DOpenQ_two_eq_opKerQ h, hdimK]
  have hg3_le : g 3 ≤ 15 := by
    have := finrank_groundSpace1DOpenQ_add_le h 1 2
    rw [show (1 : ℕ) + 2 = 3 from rfl, finrank_groundSpace1DOpenQ_one] at this
    change g 3 ≤ 3 * g 2 at this; omega
  have hg_zero : ∀ n : ℕ, 5 ≤ n → g n = 0 := fun n hn => by
    by_contra hne
    exact h5 (isFF1DOpenQ_mono hn ((isFF1DOpenQ_iff_finrank_pos h n).mpr (Nat.pos_of_ne_zero hne)))
  have hg5 : g 5 = 0 := hg_zero 5 (by decide)
  have hg6 : g 6 = 0 := hg_zero 6 (by decide)
  have hg7 : g 7 = 0 := hg_zero 7 (by decide)
  have hd0 : d' 0 = 1 := finrank_groundSpace1DOpenQ_zero (koszulDualOp h)
  have hd1 : d' 1 = 3 := finrank_groundSpace1DOpenQ_one (koszulDualOp h)
  have hd2 : d' 2 = 4 := by
    have hsum := finrank_opKerQ_add_rowSpaceQ h
    rw [show d' 2 = Module.finrank ℂ (opKerQ (koszulDualOp h)) from finrank_groundSpace1DOpenQ_two_eq_opKerQ _,
      opKerQ_koszulDualOp]
    omega
  have hd3 : g 3 = 3 + d' 3 := finrank_g3_eq_three_add_dual h hdimK
  have hd4_le : d' 4 ≤ 3 * d' 3 := by
    have := finrank_groundSpace1DOpenQ_add_le (koszulDualOp h) 1 3
    rw [show (1 : ℕ) + 3 = 4 from rfl, finrank_groundSpace1DOpenQ_one] at this; exact this
  have hd5_le : d' 5 ≤ 3 * d' 4 := by
    have := finrank_groundSpace1DOpenQ_add_le (koszulDualOp h) 1 4
    rw [show (1 : ℕ) + 4 = 5 from rfl, finrank_groundSpace1DOpenQ_one] at this; exact this
  have hd4_le2 : d' 4 ≤ 16 := by
    have := finrank_groundSpace1DOpenQ_add_le (koszulDualOp h) 2 2
    rw [show (2 : ℕ) + 2 = 4 from rfl] at this; change d' 4 ≤ d' 2 * d' 2 at this; rw [hd2] at this; exact this
  have hd5_le2 : d' 5 ≤ 4 * d' 3 := by
    have := finrank_groundSpace1DOpenQ_add_le (koszulDualOp h) 2 3
    rw [show (2 : ℕ) + 3 = 5 from rfl] at this; change d' 5 ≤ d' 2 * d' 3 at this; rw [hd2] at this; exact this
  have hd6_le1 : d' 6 ≤ 3 * d' 5 := by
    have := finrank_groundSpace1DOpenQ_add_le (koszulDualOp h) 1 5
    rw [show (1 : ℕ) + 5 = 6 from rfl, finrank_groundSpace1DOpenQ_one] at this; exact this
  have hd6_le2 : d' 6 ≤ 4 * d' 4 := by
    have := finrank_groundSpace1DOpenQ_add_le (koszulDualOp h) 2 4
    rw [show (2 : ℕ) + 4 = 6 from rfl] at this; change d' 6 ≤ d' 2 * d' 4 at this; rw [hd2] at this; exact this
  have hd6_le3 : d' 6 ≤ d' 3 * d' 3 := by
    have := finrank_groundSpace1DOpenQ_add_le (koszulDualOp h) 3 3
    rw [show (3 : ℕ) + 3 = 6 from rfl] at this; exact this
  have hd7_le1 : d' 7 ≤ 3 * d' 6 := by
    have := finrank_groundSpace1DOpenQ_add_le (koszulDualOp h) 1 6
    rw [show (1 : ℕ) + 6 = 7 from rfl, finrank_groundSpace1DOpenQ_one] at this; exact this
  have hd7_le2 : d' 7 ≤ 4 * d' 5 := by
    have := finrank_groundSpace1DOpenQ_add_le (koszulDualOp h) 2 5
    rw [show (2 : ℕ) + 5 = 7 from rfl] at this; change d' 7 ≤ d' 2 * d' 5 at this; rw [hd2] at this; exact this
  have hd7_le3 : d' 7 ≤ d' 3 * d' 4 := by
    have := finrank_groundSpace1DOpenQ_add_le (koszulDualOp h) 3 4
    rw [show (3 : ℕ) + 4 = 7 from rfl] at this; exact this
  have hg4_le1 : g 4 ≤ 3 * g 3 := by
    have := finrank_groundSpace1DOpenQ_add_le h 1 3
    rw [show (1 : ℕ) + 3 = 4 from rfl, finrank_groundSpace1DOpenQ_one] at this; exact this
  have hg4_le2 : g 4 ≤ 25 := by
    have := finrank_groundSpace1DOpenQ_add_le h 2 2
    rw [show (2 : ℕ) + 2 = 4 from rfl] at this; change g 4 ≤ g 2 * g 2 at this; rw [hg2] at this; exact this
  have hk4 := hkos 4 (by decide) (by decide)
  have hk5 := hkos 5 (by decide) (by decide)
  have hk6 := hkos 6 (by decide) (by decide)
  have hk7 := hkos 7 (by decide) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hk4 hk5 hk6 hk7
  change (((((((0 : ℤ) + (-1)^0 * (d' 0 : ℤ) * (g 4 : ℤ)) + (-1)^1 * (d' 1 : ℤ) * (g 3 : ℤ)) +
    (-1)^2 * (d' 2 : ℤ) * (g 2 : ℤ)) + (-1)^3 * (d' 3 : ℤ) * (g 1 : ℤ)) +
    (-1)^4 * (d' 4 : ℤ) * (g 0 : ℤ)) : ℤ) = 0 at hk4
  change ((((((((0 : ℤ) + (-1)^0 * (d' 0 : ℤ) * (g 5 : ℤ)) + (-1)^1 * (d' 1 : ℤ) * (g 4 : ℤ)) +
    (-1)^2 * (d' 2 : ℤ) * (g 3 : ℤ)) + (-1)^3 * (d' 3 : ℤ) * (g 2 : ℤ)) +
    (-1)^4 * (d' 4 : ℤ) * (g 1 : ℤ)) + (-1)^5 * (d' 5 : ℤ) * (g 0 : ℤ)) : ℤ) = 0 at hk5
  change (((((((((0 : ℤ) + (-1)^0 * (d' 0 : ℤ) * (g 6 : ℤ)) + (-1)^1 * (d' 1 : ℤ) * (g 5 : ℤ)) +
    (-1)^2 * (d' 2 : ℤ) * (g 4 : ℤ)) + (-1)^3 * (d' 3 : ℤ) * (g 3 : ℤ)) +
    (-1)^4 * (d' 4 : ℤ) * (g 2 : ℤ)) + (-1)^5 * (d' 5 : ℤ) * (g 1 : ℤ)) +
    (-1)^6 * (d' 6 : ℤ) * (g 0 : ℤ)) : ℤ) = 0 at hk6
  change ((((((((((0 : ℤ) + (-1)^0 * (d' 0 : ℤ) * (g 7 : ℤ)) + (-1)^1 * (d' 1 : ℤ) * (g 6 : ℤ)) +
    (-1)^2 * (d' 2 : ℤ) * (g 5 : ℤ)) + (-1)^3 * (d' 3 : ℤ) * (g 4 : ℤ)) +
    (-1)^4 * (d' 4 : ℤ) * (g 3 : ℤ)) + (-1)^5 * (d' 5 : ℤ) * (g 2 : ℤ)) +
    (-1)^6 * (d' 6 : ℤ) * (g 1 : ℤ)) + (-1)^7 * (d' 7 : ℤ) * (g 0 : ℤ)) : ℤ) = 0 at hk7
  norm_num [hg0, hg1, hg2, hg5, hg6, hg7, hd0, hd1, hd2] at hk4 hk5 hk6 hk7
  rw [hd3] at hk4 hk5 hk6 hk7 hg4_le1
  push_cast at hk4 hk5 hk6 hk7
  -- `d' 3 ∈ [0, 12]`; for each of the 13 values, `hk4, hk5, hk6, hk7` become linear in `g 4` and contradict `d' 7 ≥ 0`!
  have hd3_le : d' 3 ≤ 12 := by omega
  generalize hD3 : d' 3 = k at *
  interval_cases k <;> omega

end KoszulBridge


/-! ### Part 4: Theorem B-H2 — Exact General Qutrit Rank-4 `g_3 = 3` 1D Open Cutoff (`= 6`) -/

section Rank4G3Three

set_option maxHeartbeats 800000 in
/-- **Atkinson–Lloyd `5 × 3` Obstruction**:
    No 3-dimensional space `M : ℂ³ →ₗ M_{5 × 3}(ℂ)` of rank-`≤ 2` matrices with no common right
    kernel can have full 5-dimensional column span! -/
theorem bounded_rank2_mat53_impossible
    (M : Qudit 3 →ₗ[ℂ] Matrix (Fin 5) (Fin 3) ℂ)
    (hrk : ∀ z : Qudit 3, Module.finrank ℂ (LinearMap.range (M z).mulVecLin) ≤ 2)
    (hno_right : ∀ v : Fin 3 → ℂ, (∀ z : Qudit 3, M z *ᵥ v = 0) → v = 0)
    (hfull_img : (⨆ z : Qudit 3, LinearMap.range (M z).mulVecLin) = ⊤) : False := by
  classical
  -- Step 0: Must exist `z₀` with `rank (M z₀) = 2` (if all `rank ≤ 1`, same dichotomy as `4 × 3` gives common right kernel!).
  have hex_rk2 : ∃ z₀ : Qudit 3, Module.finrank ℂ (LinearMap.range (M z₀).mulVecLin) = 2 := by
    by_contra hall; push Not at hall
    have hrk1 : ∀ z : Qudit 3, Module.finrank ℂ (LinearMap.range (M z).mulVecLin) ≤ 1 := fun z => by
      have hle := hrk z; have hne := hall z; omega
    have hex0 : ∃ z₀ : Qudit 3, M z₀ ≠ 0 := by
      by_contra h0; push Not at h0
      have hbot : (⨆ z : Qudit 3, LinearMap.range (M z).mulVecLin) = ⊥ := by
        rw [eq_bot_iff]; exact iSup_le fun z => by rw [h0 z, Matrix.mulVecLin_zero, LinearMap.range_zero]
      rw [hbot] at hfull_img
      have : Module.finrank ℂ (Fin 5 → ℂ) = 0 := by rw [← finrank_top, ← hfull_img, finrank_bot]
      simp at this
    rcases hex0 with ⟨z₀, hz₀⟩
    have hex_v1 : ∃ v₁ : Fin 3 → ℂ, M z₀ *ᵥ v₁ ≠ 0 := by
      by_contra h0; push Not at h0; apply hz₀; ext i j
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congr_fun (h0 (Pi.single j 1)) i
    rcases hex_v1 with ⟨v₁, hv₁⟩
    let u₀ : Fin 5 → ℂ := M z₀ *ᵥ v₁
    have hdim_r0 : Module.finrank ℂ (LinearMap.range (M z₀).mulVecLin) = 1 := by
      have hpos : 0 < Module.finrank ℂ (LinearMap.range (M z₀).mulVecLin) := by
        rw [Module.finrank_pos_iff]; exact ⟨⟨⟨u₀, v₁, rfl⟩, 0, fun e => hv₁ (congr_arg Subtype.val e)⟩⟩
      have hle := hrk1 z₀; omega
    have hspan_r0 : Submodule.span ℂ ({u₀} : Set (Fin 5 → ℂ)) = LinearMap.range (M z₀).mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (by rintro _ rfl; exact ⟨v₁, rfl⟩))
        (by rw [finrank_span_singleton hv₁, hdim_r0])
    let U0 : Submodule ℂ (Fin 3 → ℂ) := LinearMap.ker (M z₀).mulVecLin
    have hdimU0 : Module.finrank ℂ U0 = 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (M z₀).mulVecLin
      have h3 : Module.finrank ℂ (Fin 3 → ℂ) = 3 := by simp
      rw [hdim_r0, h3] at hrn
      change Module.finrank ℂ (LinearMap.ker (M z₀).mulVecLin) = 2; omega
    have hkill_indep : ∀ z : Qudit 3, ¬ (LinearMap.range (M z).mulVecLin ≤ LinearMap.range (M z₀).mulVecLin) →
        ∀ u ∈ U0, M z *ᵥ u = 0 := by
      intro z hnotle u hu; by_contra hne0
      have hspan_of_rk1 : ∀ (z' : Qudit 3) (x y : Fin 3 → ℂ), M z' *ᵥ x ≠ 0 →
          M z' *ᵥ y ∈ Submodule.span ℂ ({M z' *ᵥ x} : Set (Fin 5 → ℂ)) := fun z' x y hx' => by
        have hsub : Submodule.span ℂ ({M z' *ᵥ x} : Set _) ≤ LinearMap.range (M z').mulVecLin :=
          Submodule.span_le.mpr (by rintro _ rfl; exact ⟨x, rfl⟩)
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
  have hz₀_ne : z₀ ≠ 0 := fun h0 => by rw [h0, map_zero, Matrix.mulVecLin_zero, LinearMap.range_zero, finrank_bot] at hz₀_rk2; omega
  -- Step 1: Normalize via invertible `P ∈ M₅(ℂ)` and `Q ∈ M₃(ℂ)` so `N z₀ = [I₂, 0; 0, 0]`.
  let K0 : Submodule ℂ (Fin 3 → ℂ) := LinearMap.ker (M z₀).mulVecLin
  have hdimK0 : Module.finrank ℂ K0 = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (M z₀).mulVecLin
    have h3 : Module.finrank ℂ (Fin 3 → ℂ) = 3 := by simp
    rw [hz₀_rk2, h3] at hrn
    change Module.finrank ℂ (LinearMap.ker (M z₀).mulVecLin) = 1; omega
  obtain ⟨C0, hC0⟩ := Submodule.exists_isCompl K0
  have hdimC0 : Module.finrank ℂ C0 = 2 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hC0; simp at hsum; omega
  let bC0 : Module.Basis (Fin 2) ℂ C0 := Module.finBasisOfFinrankEq ℂ C0 hdimC0
  let bK0 : Module.Basis (Fin 1) ℂ K0 := Module.finBasisOfFinrankEq ℂ K0 hdimK0
  let qVec : Fin 3 → (Fin 3 → ℂ) := ![(bC0 0).val, (bC0 1).val, (bK0 0).val]
  let Qmat : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => qVec j i
  have hq_li : LinearIndependent ℂ qVec := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_three] at hg
    have hmemC : g 0 • (bC0 0).val + g 1 • (bC0 1).val ∈ C0 := C0.add_mem (C0.smul_mem _ (bC0 0).2) (C0.smul_mem _ (bC0 1).2)
    have hmemK : g 2 • (bK0 0).val ∈ K0 := K0.smul_mem _ (bK0 0).2
    have hzeroK : g 2 • (bK0 0).val = 0 := by
      have hin : g 2 • (bK0 0).val ∈ K0 ⊓ C0 := ⟨hmemK, (eq_neg_of_add_eq_zero_right (by simpa [qVec] using hg)) ▸ C0.neg_mem hmemC⟩
      rwa [hC0.inf_eq_bot, Submodule.mem_bot] at hin
    have hzeroK' : g 2 • bK0 0 = 0 := Subtype.ext hzeroK
    have hg2 : g 2 = 0 := Fintype.linearIndependent_iff.mp bK0.linearIndependent (fun _ => g 2) (by simpa using hzeroK') 0
    have hzeroC : g 0 • bC0 0 + g 1 • bC0 1 = 0 := Subtype.ext (by
      have h1 : g 0 • (bC0 0).val + g 1 • (bC0 1).val + g 2 • (bK0 0).val = 0 := by simpa [qVec] using hg
      rwa [hg2, zero_smul, add_zero] at h1)
    have hg01 := Fintype.linearIndependent_iff.mp bC0.linearIndependent ![g 0, g 1] (by rw [Fin.sum_univ_two]; exact hzeroC)
    intro i; fin_cases i; exact hg01 0; exact hg01 1; exact hg2
  have hQ_unit : IsUnit Qmat.det := by
    rw [isUnit_iff_ne_zero]; intro hd0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0
    have hsum : ∑ j : Fin 3, v j • qVec j = 0 := by
      ext i; have hi := congr_fun hv0 i
      simp only [Qmat, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hi]; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    exact hv_ne (funext (Fintype.linearIndependent_iff.mp hq_li v hsum))
  let p0 : Fin 5 → ℂ := M z₀ *ᵥ qVec 0
  let p1 : Fin 5 → ℂ := M z₀ *ᵥ qVec 1
  have hp01_li : LinearIndependent ℂ ![p0, p1] := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
    have hker : g 0 • (bC0 0).val + g 1 • (bC0 1).val ∈ K0 := by
      change M z₀ *ᵥ (g 0 • (bC0 0).val + g 1 • (bC0 1).val) = 0
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; exact hg
    have hmemC : g 0 • (bC0 0).val + g 1 • (bC0 1).val ∈ C0 := C0.add_mem (C0.smul_mem _ (bC0 0).2) (C0.smul_mem _ (bC0 1).2)
    have hzero : g 0 • bC0 0 + g 1 • bC0 1 = 0 := Subtype.ext (by
      have hin : g 0 • (bC0 0).val + g 1 • (bC0 1).val ∈ K0 ⊓ C0 := ⟨hker, hmemC⟩
      rwa [hC0.inf_eq_bot, Submodule.mem_bot] at hin)
    exact Fintype.linearIndependent_iff.mp bC0.linearIndependent g (by rw [Fin.sum_univ_two]; exact hzero)
  let R0 : Submodule ℂ (Fin 5 → ℂ) := Submodule.span ℂ (Set.range ![p0, p1])
  have hdimR0 : Module.finrank ℂ R0 = 2 := by rw [finrank_span_eq_card hp01_li, Fintype.card_fin]
  obtain ⟨D0, hD0⟩ := Submodule.exists_isCompl R0
  have hdimD0 : Module.finrank ℂ D0 = 3 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hD0; simp at hsum; omega
  let bD0 : Module.Basis (Fin 3) ℂ D0 := Module.finBasisOfFinrankEq ℂ D0 hdimD0
  let pVec : Fin 5 → (Fin 5 → ℂ) := ![p0, p1, (bD0 0).val, (bD0 1).val, (bD0 2).val]
  let Pinv : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun i j => pVec j i
  have hp_li : LinearIndependent ℂ pVec := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_five] at hg
    have hmemR : g 0 • p0 + g 1 • p1 ∈ R0 := R0.add_mem (R0.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩)) (R0.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))
    have hmemD : g 2 • (bD0 0).val + g 3 • (bD0 1).val + g 4 • (bD0 2).val ∈ D0 :=
      D0.add_mem (D0.add_mem (D0.smul_mem _ (bD0 0).2) (D0.smul_mem _ (bD0 1).2)) (D0.smul_mem _ (bD0 2).2)
    have hsum' : (g 0 • p0 + g 1 • p1) + (g 2 • (bD0 0).val + g 3 • (bD0 1).val + g 4 • (bD0 2).val) = 0 := by
      simpa [pVec, add_assoc] using hg
    have hzeroD : g 2 • (bD0 0).val + g 3 • (bD0 1).val + g 4 • (bD0 2).val = 0 := by
      have hin : g 2 • (bD0 0).val + g 3 • (bD0 1).val + g 4 • (bD0 2).val ∈ R0 ⊓ D0 :=
        ⟨(eq_neg_of_add_eq_zero_right hsum') ▸ R0.neg_mem hmemR, hmemD⟩
      rwa [hD0.inf_eq_bot, Submodule.mem_bot] at hin
    have hzeroR : g 0 • p0 + g 1 • p1 = 0 := by rwa [hzeroD, add_zero] at hsum'
    have hg01 := Fintype.linearIndependent_iff.mp hp01_li ![g 0, g 1] (by rw [Fin.sum_univ_two]; exact hzeroR)
    have hg234 := Fintype.linearIndependent_iff.mp bD0.linearIndependent ![g 2, g 3, g 4] (by
      rw [Fin.sum_univ_three]; exact Subtype.ext hzeroD)
    intro i; fin_cases i; exact hg01 0; exact hg01 1; exact hg234 0; exact hg234 1; exact hg234 2
  have hPinv_unit : IsUnit Pinv.det := by
    rw [isUnit_iff_ne_zero]; intro hd0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0
    have hsum : ∑ j : Fin 5, v j • pVec j = 0 := by
      ext i; have hi := congr_fun hv0 i
      simp only [Pinv, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hi]; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    exact hv_ne (funext (Fintype.linearIndependent_iff.mp hp_li v hsum))
  let Pmat : Matrix (Fin 5) (Fin 5) ℂ := Pinv⁻¹
  let N : Qudit 3 →ₗ[ℂ] Matrix (Fin 5) (Fin 3) ℂ :=
    { toFun := fun z => Pmat * M z * Qmat
      map_add' := fun _ _ => by simp [map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ => by simp [map_smul, Matrix.mul_smul, Matrix.smul_mul] }
  have hN_z0 : N z₀ = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]] := by
    have hmul : Pinv * (Pmat * M z₀ * Qmat) = M z₀ * Qmat := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPinv_unit, Matrix.one_mul]
    have hmul2 : Pinv * Matrix.of (![![1, 0, 0], ![0, 1, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]] : Fin 5 → Fin 3 → ℂ) = M z₀ * Qmat := by
      ext i j
      have hcol : (M z₀ * Qmat) i j = (M z₀ *ᵥ qVec j) i := by
        simp [Qmat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hcol]; fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_five, Pinv, pVec, p0]
      · simp [Matrix.mul_apply, Fin.sum_univ_five, Pinv, pVec, p1]
      · have h0 : M z₀ *ᵥ qVec 2 = 0 := (bK0 0).2
        simp [Matrix.mul_apply, Fin.sum_univ_five, h0]
    have hinv := congr_arg (Pmat * ·) (hmul.trans hmul2.symm)
    simp only [Pmat, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPinv_unit, Matrix.one_mul] at hinv
    exact hinv
  have hN_rk : ∀ z : Qudit 3, Module.finrank ℂ (LinearMap.range (N z).mulVecLin) ≤ 2 := fun z => by
    have hle : LinearMap.range (N z).mulVecLin ≤ (LinearMap.range (M z).mulVecLin).map Pmat.mulVecLin := by
      rintro _ ⟨v, rfl⟩; refine ⟨M z *ᵥ (Qmat *ᵥ v), ⟨Qmat *ᵥ v, rfl⟩, by simp [N, Matrix.mulVec_mulVec]⟩
    exact ((Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)).trans (hrk z)
  have hN_no_right : ∀ v : Fin 3 → ℂ, (∀ z : Qudit 3, N z *ᵥ v = 0) → v = 0 := fun v hv => by
    have hQv : Qmat *ᵥ v = 0 := hno_right (Qmat *ᵥ v) fun z => by
      have h1 := congr_arg (Pinv *ᵥ ·) (hv z)
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec] at h1
      change (Pinv * (Pinv⁻¹ * M z * Qmat)) *ᵥ v = 0 at h1
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPinv_unit,
        Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1; exact h1
    have h2 := congr_arg (Qmat⁻¹ *ᵥ ·) hQv
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQ_unit] using h2
  have hN_full : (⨆ z : Qudit 3, LinearMap.range (N z).mulVecLin) = ⊤ := by
    rw [eq_top_iff]; intro w _
    have hw : Pinv *ᵥ w ∈ (⨆ z : Qudit 3, LinearMap.range (M z).mulVecLin) := by rw [hfull_img]; trivial
    have hmap := Submodule.mem_map_of_mem (f := Pmat.mulVecLin) hw
    rw [Submodule.map_iSup] at hmap
    have heq_w : Pmat *ᵥ (Pinv *ᵥ w) = w := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hPinv_unit, Matrix.one_mulVec]
    have hle_sup : (⨆ z : Qudit 3, (LinearMap.range (M z).mulVecLin).map Pmat.mulVecLin) ≤
        ⨆ z : Qudit 3, LinearMap.range (N z).mulVecLin := by
      refine iSup_le fun z => ?_; rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      refine Submodule.mem_iSup_of_mem z ⟨Qmat⁻¹ *ᵥ x, by simp [N, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQ_unit]⟩
    exact hle_sup (heq_w ▸ hmap)
  -- Step 2: Every `3 × 3` submatrix on rows `(0, 1, r)` (`r ∈ {2, 3, 4}`) of `t • N z₀ + N z` has `det = 0`!
  have hsub3_det : ∀ (z : Qudit 3) (r : Fin 5),
      (Matrix.of ![![N z 0 0, N z 0 1, N z 0 2], ![N z 1 0, N z 1 1, N z 1 2], ![N z r 0, N z r 1, N z r 2]] :
        Matrix (Fin 3) (Fin 3) ℂ).det = 0 := fun z r => by
    have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker (N z).mulVecLin) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (N z).mulVecLin
      have hle := hN_rk z; simp at hrn; omega
    have hker_ne : LinearMap.ker (N z).mulVecLin ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hker_pos; omega
    obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    rw [← Matrix.exists_mulVec_eq_zero_iff]; refine ⟨v, hv_ne, ?_⟩
    ext i; fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hv_ker 0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hv_ker 1
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hv_ker r
  have hrow_quad : ∀ (z : Qudit 3) (r : Fin 5), 2 ≤ r.val →
      N z r 2 = 0 ∧ N z r 0 * N z 0 2 + N z r 1 * N z 1 2 = 0 := fun z r hr => by
    have hpoly : ∀ t : ℂ,
        (Matrix.of ![![t + N z 0 0, N z 0 1, N z 0 2], ![N z 1 0, t + N z 1 1, N z 1 2],
          ![N z r 0, N z r 1, N z r 2]] : Matrix (Fin 3) (Fin 3) ℂ).det = 0 := fun t => by
      have hd := hsub3_det (t • z₀ + z) r
      have hN0 : N z₀ 0 0 = 1 ∧ N z₀ 0 1 = 0 ∧ N z₀ 0 2 = 0 ∧ N z₀ 1 0 = 0 ∧ N z₀ 1 1 = 1 ∧ N z₀ 1 2 = 0 := by
        rw [hN_z0]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hr0 : N z₀ r 0 = 0 ∧ N z₀ r 1 = 0 ∧ N z₀ r 2 = 0 := by
        rw [hN_z0]; fin_cases r <;> simp at hr ⊢
      convert hd using 2; ext i j
      fin_cases i <;> fin_cases j <;> simp [map_add, map_smul, hN0, hr0]
    have h0 := hpoly 0; have h1 := hpoly 1; have hm1 := hpoly (-1)
    rw [Matrix.det_fin_three] at h0 h1 hm1
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, zero_add] at h0 h1 hm1
    have hr2 : N z r 2 = 0 := by linear_combination (h1 + hm1 - 2 * h0) / 2
    have hq : N z r 0 * N z 0 2 + N z r 1 * N z 1 2 = 0 := by
      rw [hr2] at h1 hm1; linear_combination -(h1 - hm1) / 2
    exact ⟨hr2, hq⟩
  have hpol : ∀ (z z' : Qudit 3) (r : Fin 5), 2 ≤ r.val →
      (N z r 0 * N z' 0 2 + N z r 1 * N z' 1 2) + (N z' r 0 * N z 0 2 + N z' r 1 * N z 1 2) = 0 := fun z z' r hr => by
    have h1 := (hrow_quad z r hr).2
    have h2 := (hrow_quad z' r hr).2
    have h3 := (hrow_quad (z + z') r hr).2
    simp only [map_add, Matrix.add_apply] at h3
    linear_combination h3 - h1 - h2
  -- Step 3: Split on `dim range C` where `C z = ![N z 0 2, N z 1 2]`:
  let C : Qudit 3 →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun z => ![N z 0 2, N z 1 2]
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp [map_add]
      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp [map_smul] }
  have hC_ne : LinearMap.range C ≠ ⊥ := by
    intro hbot
    have he2 : (Pi.single 2 1 : Fin 3 → ℂ) = 0 := hN_no_right (Pi.single 2 1) fun z => by
      have h0 : C z = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ ⟨z, rfl⟩)
      ext i; fin_cases i
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, C] using congr_fun h0 0
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, C] using congr_fun h0 1
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using (hrow_quad z 2 (by decide)).1
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using (hrow_quad z 3 (by decide)).1
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using (hrow_quad z 4 (by decide)).1
    have := congr_fun he2 2; simp at this
  have hC_pos : 0 < Module.finrank ℂ (LinearMap.range C) := by
    rw [Module.finrank_pos_iff]; obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
    exact ⟨⟨⟨x, hx⟩, 0, fun e => hx0 (congr_arg Subtype.val e)⟩⟩
  have hC_le2 : Module.finrank ℂ (LinearMap.range C) ≤ 2 := (Submodule.finrank_le _).trans (by simp)
  by_cases hC2 : Module.finrank ℂ (LinearMap.range C) = 2
  · -- **Case A (`dim range C = 2`)**: every `N z *ᵥ u` lands in `span {e₀, e₁, v_α}` (dim ≤ 3 < 5)!
    have hC_top : LinearMap.range C = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hC2]; simp)
    obtain ⟨z₁, hz₁⟩ := (eq_top_iff.mp hC_top) (Submodule.mem_top : (![1, 0] : Fin 2 → ℂ) ∈ ⊤)
    obtain ⟨z₂, hz₂⟩ := (eq_top_iff.mp hC_top) (Submodule.mem_top : (![0, 1] : Fin 2 → ℂ) ∈ ⊤)
    have hz1_c : N z₁ 0 2 = 1 ∧ N z₁ 1 2 = 0 := ⟨congr_fun hz₁ 0, congr_fun hz₁ 1⟩
    have hz2_c : N z₂ 0 2 = 0 ∧ N z₂ 1 2 = 1 := ⟨congr_fun hz₂ 0, congr_fun hz₂ 1⟩
    let α : Fin 5 → ℂ := fun r => if 2 ≤ r.val then N z₁ r 1 else 0
    have hrow_eq : ∀ (z : Qudit 3) (r : Fin 5), 2 ≤ r.val →
        N z r 0 = -α r * N z 1 2 ∧ N z r 1 = α r * N z 0 2 := fun z r hr => by
      have h10 : N z₁ r 0 = 0 := by have := (hrow_quad z₁ r hr).2; rw [hz1_c.1, hz1_c.2] at this; linear_combination this
      have h21 : N z₂ r 1 = 0 := by have := (hrow_quad z₂ r hr).2; rw [hz2_c.1, hz2_c.2] at this; linear_combination this
      have h20 : N z₂ r 0 = -N z₁ r 1 := by
        have := hpol z₁ z₂ r hr; rw [hz1_c.1, hz1_c.2, hz2_c.1, hz2_c.2, h10, h21] at this; linear_combination this
      have p1 := hpol z z₁ r hr; rw [hz1_c.1, hz1_c.2, h10] at p1
      have p2 := hpol z z₂ r hr; rw [hz2_c.1, hz2_c.2, h21, h20] at p2
      simp only [α, hr, ↓reduceIte]
      exact ⟨by linear_combination p1, by linear_combination p2⟩
    let S3 : Submodule ℂ (Fin 5 → ℂ) := Submodule.span ℂ (Set.range ![Pi.single 0 1, Pi.single 1 1, α])
    have hle_S3 : (⨆ z : Qudit 3, LinearMap.range (N z).mulVecLin) ≤ S3 := by
      refine iSup_le fun z => ?_; rintro _ ⟨u, rfl⟩
      have heq : N z *ᵥ u = ((N z *ᵥ u) 0) • Pi.single 0 (1 : ℂ) +
          ((N z *ᵥ u) 1) • Pi.single 1 (1 : ℂ) + (N z 0 2 * u 1 - N z 1 2 * u 0) • α := by
        ext r
        by_cases hr : 2 ≤ r.val
        · obtain ⟨h0, h1⟩ := hrow_eq z r hr
          have h2 := (hrow_quad z r hr).1
          have hr0 : r ≠ 0 := fun e => by subst e; omega
          have hr1 : r ≠ 1 := fun e => by subst e; omega
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1, h2, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, Pi.single_apply, hr0, hr1, ↓reduceIte, mul_zero, zero_add, add_zero]
          ring
        · have : r = 0 ∨ r = 1 := by fin_cases r <;> omega
          rcases this with rfl | rfl <;> simp [α]
      rw [Matrix.mulVecLin_apply, heq]
      exact S3.add_mem (S3.add_mem (S3.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
        (S3.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))) (S3.smul_mem _ (Submodule.subset_span ⟨2, rfl⟩))
    have hdim_le3 : Module.finrank ℂ S3 ≤ 3 := by
      let f3 : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 5 → ℂ) :=
        { toFun := fun g => g 0 • Pi.single (0 : Fin 5) (1 : ℂ) + g 1 • Pi.single 1 1 + g 2 • α
          map_add' := fun _ _ => by simp only [Pi.add_apply, add_smul]; abel
          map_smul' := fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul, smul_add, smul_smul, RingHom.id_apply] }
      have hS3_le : S3 ≤ LinearMap.range f3 := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact ⟨Pi.single 0 1, by simp [f3]⟩
        · exact ⟨Pi.single 1 1, by simp [f3]⟩
        · exact ⟨Pi.single 2 1, by simp [f3]⟩
      have h3 : Module.finrank ℂ (Fin 3 → ℂ) = 3 := by simp
      exact (Submodule.finrank_mono hS3_le).trans ((LinearMap.finrank_range_le f3).trans (by rw [h3]))
    have h5 := Submodule.finrank_mono hle_S3
    rw [hN_full, finrank_top] at h5
    have h5_eq : Module.finrank ℂ (Fin 5 → ℂ) = 5 := by simp
    rw [h5_eq] at h5
    exact absurd (h5.trans hdim_le3) (by decide)
  · -- **Case B (`dim range C = 1`)**: every `N z *ᵥ u` lands in `span {e₀, e₁} ⊔ range β_emb` (dim ≤ 2 + 2 = 4 < 5)!
    have hC1 : Module.finrank ℂ (LinearMap.range C) = 1 := by omega
    obtain ⟨c, ⟨z_c, hzc_eq⟩, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
    have hC_eq : LinearMap.range C = Submodule.span ℂ ({c} : Set (Fin 2 → ℂ)) :=
      (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (show c ∈ LinearMap.range C from ⟨z_c, hzc_eq⟩)))
        (by rw [finrank_span_singleton hc_ne, hC1])).symm
    have hzc_c : N z_c 0 2 = c 0 ∧ N z_c 1 2 = c 1 := ⟨congr_fun hzc_eq 0, congr_fun hzc_eq 1⟩
    have horth : ∀ (z : Qudit 3) (r : Fin 5), 2 ≤ r.val → c 0 * N z r 0 + c 1 * N z r 1 = 0 := fun z r hr => by
      have hm : C z ∈ Submodule.span ℂ ({c} : Set _) := hC_eq ▸ ⟨z, rfl⟩
      rw [Submodule.mem_span_singleton] at hm; rcases hm with ⟨γ, hγ⟩
      have hz02 : N z 0 2 = γ * c 0 := (congr_fun hγ 0).symm
      have hz12 : N z 1 2 = γ * c 1 := (congr_fun hγ 1).symm
      have hq := (hrow_quad z_c r hr).2; rw [hzc_c.1, hzc_c.2] at hq
      have hp := hpol z_c z r hr; rw [hzc_c.1, hzc_c.2, hz02, hz12] at hp
      linear_combination hp - γ * hq
    have hc_or : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact hc_ne (by ext i; fin_cases i; exact hboth.1; exact hboth.2)
    -- Define `β_emb : Qudit 3 →ₗ (Fin 5 → ℂ)` carrying rows `{2, 3, 4}`; kills `z₀ ≠ 0`, so `dim range ≤ 2`!
    let β_emb : Qudit 3 →ₗ[ℂ] (Fin 5 → ℂ) :=
      { toFun := fun z r => if 2 ≤ r.val then (if c 0 ≠ 0 then (c 0)⁻¹ * N z r 1 else -(c 1)⁻¹ * N z r 0) else 0
        map_add' := fun _ _ => by ext r; by_cases hr : 2 ≤ r.val <;> by_cases hc0 : c 0 ≠ 0 <;> simp [hr, hc0, map_add, mul_add]
        map_smul' := fun _ _ => by
          ext r; by_cases hr : 2 ≤ r.val
          · by_cases hc0 : c 0 ≠ 0 <;> (simp [hr, hc0, map_smul]; ring)
          · simp [hr] }
    have hβ_z0 : β_emb z₀ = 0 := by
      ext r; change (if 2 ≤ r.val then (if c 0 ≠ 0 then (c 0)⁻¹ * N z₀ r 1 else -(c 1)⁻¹ * N z₀ r 0) else 0) = 0
      by_cases hr : 2 ≤ r.val
      · have hr0 : N z₀ r 0 = 0 ∧ N z₀ r 1 = 0 := by rw [hN_z0]; fin_cases r <;> simp at hr ⊢
        by_cases hc0 : c 0 ≠ 0 <;> simp [hr, hc0, hr0.1, hr0.2]
      · simp [hr]
    have hβ_dim : Module.finrank ℂ (LinearMap.range β_emb) ≤ 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker β_emb
      have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker β_emb) := by
        rw [Module.finrank_pos_iff]; exact ⟨⟨⟨z₀, hβ_z0⟩, 0, fun e => hz₀_ne (congr_arg Subtype.val e)⟩⟩
      have h3 : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
      rw [h3] at hrn; omega
    have hrow_β : ∀ (z : Qudit 3) (r : Fin 5), 2 ≤ r.val →
        N z r 0 = (-c 1) * β_emb z r ∧ N z r 1 = c 0 * β_emb z r := fun z r hr => by
      have ho := horth z r hr
      by_cases hc0 : c 0 ≠ 0
      · have hβ : β_emb z r = (c 0)⁻¹ * N z r 1 := by simp [β_emb, hr, hc0]
        rw [hβ]; constructor
        · field_simp [hc0]; linear_combination ho
        · field_simp [hc0]
      · have hβ : β_emb z r = -(c 1)⁻¹ * N z r 0 := by simp [β_emb, hr, hc0]
        push Not at hc0
        have hc1 : c 1 ≠ 0 := hc_or.resolve_left (by simp [hc0])
        rw [hβ, hc0, zero_mul]; constructor
        · field_simp [hc1]
        · rw [hc0, zero_mul, zero_add] at ho; exact (mul_eq_zero.mp ho).resolve_left hc1
    let S2 : Submodule ℂ (Fin 5 → ℂ) := Submodule.span ℂ (Set.range ![Pi.single 0 1, Pi.single 1 1])
    have hle_S4 : (⨆ z : Qudit 3, LinearMap.range (N z).mulVecLin) ≤ S2 ⊔ LinearMap.range β_emb := by
      refine iSup_le fun z => ?_; rintro _ ⟨u, rfl⟩
      have heq : N z *ᵥ u = ((N z *ᵥ u) 0 • Pi.single 0 (1 : ℂ) + (N z *ᵥ u) 1 • Pi.single 1 (1 : ℂ)) +
          (-c 1 * u 0 + c 0 * u 1) • β_emb z := by
        ext r
        by_cases hr : 2 ≤ r.val
        · obtain ⟨h0, h1⟩ := hrow_β z r hr
          have h2 := (hrow_quad z r hr).1
          have hr0 : r ≠ 0 := fun e => by subst e; omega
          have hr1 : r ≠ 1 := fun e => by subst e; omega
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1, h2, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, Pi.single_apply, hr0, hr1, ↓reduceIte, mul_zero, zero_add, add_zero]
          ring
        · have : r = 0 ∨ r = 1 := by fin_cases r <;> omega
          rcases this with rfl | rfl
          · have hz0 : β_emb z 0 = 0 := by simp [β_emb]
            simp [hz0]
          · have hz1 : β_emb z 1 = 0 := by simp [β_emb]
            simp [hz1]
      rw [Matrix.mulVecLin_apply, heq]
      refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ⟨(-c 1 * u 0 + c 0 * u 1) • z, map_smul β_emb _ _⟩)
      exact S2.add_mem (S2.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩)) (S2.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))
    have hS2_le2 : Module.finrank ℂ S2 ≤ 2 := by
      let f2 : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 5 → ℂ) :=
        { toFun := fun g => g 0 • Pi.single (0 : Fin 5) (1 : ℂ) + g 1 • Pi.single (1 : Fin 5) (1 : ℂ)
          map_add' := fun _ _ => by simp only [Pi.add_apply, add_smul]; abel
          map_smul' := fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul, smul_add, smul_smul, RingHom.id_apply] }
      have hS2_le : S2 ≤ LinearMap.range f2 := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact ⟨Pi.single 0 1, by simp [f2]⟩
        · exact ⟨Pi.single 1 1, by simp [f2]⟩
      have h2 : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by simp
      exact (Submodule.finrank_mono hS2_le).trans ((LinearMap.finrank_range_le f2).trans (by rw [h2]))
    have hsup_le4 : Module.finrank ℂ ↥(S2 ⊔ LinearMap.range β_emb) ≤ 4 := by
      have hle : Module.finrank ℂ ↥(S2 ⊔ LinearMap.range β_emb) ≤ Module.finrank ℂ S2 + Module.finrank ℂ (LinearMap.range β_emb) := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq S2 (LinearMap.range β_emb); omega
      exact hle.trans (Nat.add_le_add hS2_le2 hβ_dim)
    have h5 := (Submodule.finrank_mono hle_S4).trans hsup_le4
    rw [hN_full, finrank_top] at h5
    have h5_eq : Module.finrank ℂ (Fin 5 → ℂ) = 5 := by simp
    rw [h5_eq] at h5; exact absurd h5 (by decide)

/-- Exact `S_3`-invariant 10-equation obstruction for `so₃ · V ≤ so₃ + span {M₁, M₂}`:
    If `W ≤ Sym₃(ℂ)` has `dim W ≤ 2`, then the subspace of triples `T : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ`
    with `∀ k, T k ∈ W` satisfying `∀ a, T a a a = 0`, `∀ a ≠ b, T b a a + 2 * T a a b = 0`, and
    `T 0 1 2 + T 1 0 2 + T 2 0 1 = 0` has dimension `≤ 1`! -/
private lemma symTriple_sol_dim_le_one
    (W : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ))
    (hW_sym : ∀ S ∈ W, Sᵀ = S)
    (hW_dim : Module.finrank ℂ W ≤ 2) :
    Module.finrank ℂ ({
      carrier := { T : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ |
        (∀ k : Fin 3, T k ∈ W) ∧
        (∀ a : Fin 3, T a a a = 0) ∧
        (∀ a b : Fin 3, a ≠ b → T b a a + 2 * T a a b = 0) ∧
        (T 0 1 2 + T 1 0 2 + T 2 0 1 = 0) }
      add_mem' := fun {T₁ T₂} h1 h2 =>
        ⟨fun k => W.add_mem (h1.1 k) (h2.1 k),
         fun a => by simp [h1.2.1 a, h2.2.1 a],
         fun a b hab => by simp only [Pi.add_apply, Matrix.add_apply]; linear_combination h1.2.2.1 a b hab + h2.2.2.1 a b hab,
         by simp only [Pi.add_apply, Matrix.add_apply]; linear_combination h1.2.2.2 + h2.2.2.2⟩
      zero_mem' := ⟨fun _ => W.zero_mem, fun _ => rfl, fun _ _ _ => by simp, by simp⟩
      smul_mem' := fun α {T} h1 =>
        ⟨fun k => W.smul_mem α (h1.1 k),
         fun a => by simp [h1.2.1 a],
         fun a b hab => by simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]; linear_combination α * h1.2.2.1 a b hab,
         by simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]; linear_combination α * h1.2.2.2⟩ } :
      Submodule ℂ (Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)) ≤ 1 := by
  classical
  -- Name the solution submodule as a helper parameterized by `W`, so permutation `σ : Equiv.Perm (Fin 3)` acts cleanly!
  let solOf (W' : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ)) : Submodule ℂ (Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) :=
    { carrier := { T | (∀ k, T k ∈ W') ∧ (∀ a, T a a a = 0) ∧
        (∀ a b, a ≠ b → T b a a + 2 * T a a b = 0) ∧ (T 0 1 2 + T 1 0 2 + T 2 0 1 = 0) }
      add_mem' := fun {T₁ T₂} h1 h2 =>
        ⟨fun k => W'.add_mem (h1.1 k) (h2.1 k), fun a => by simp [h1.2.1 a, h2.2.1 a],
         fun a b hab => by simp only [Pi.add_apply, Matrix.add_apply]; linear_combination h1.2.2.1 a b hab + h2.2.2.1 a b hab,
         by simp only [Pi.add_apply, Matrix.add_apply]; linear_combination h1.2.2.2 + h2.2.2.2⟩
      zero_mem' := ⟨fun _ => W'.zero_mem, fun _ => rfl, fun _ _ _ => by simp, by simp⟩
      smul_mem' := fun α {T} h1 =>
        ⟨fun k => W'.smul_mem α (h1.1 k), fun a => by simp [h1.2.1 a],
         fun a b hab => by simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]; linear_combination α * h1.2.2.1 a b hab,
         by simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]; linear_combination α * h1.2.2.2⟩ }
  change Module.finrank ℂ (solOf W) ≤ 1
  -- Permutation invariance of `solOf`!
  have hperm_eq : ∀ (σ : Equiv.Perm (Fin 3)),
      let permMat : Matrix (Fin 3) (Fin 3) ℂ ≃ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
        { toFun := fun M => Matrix.of fun i j => M (σ i) (σ j)
          invFun := fun M => Matrix.of fun i j => M (σ.symm i) (σ.symm j)
          left_inv := fun M => by ext i j; simp
          right_inv := fun M => by ext i j; simp
          map_add' := fun _ _ => by ext i j; rfl
          map_smul' := fun _ _ => by ext i j; rfl }
      Module.finrank ℂ (solOf W) = Module.finrank ℂ (solOf (W.map permMat.toLinearMap)) := fun σ => by
    let permMat : Matrix (Fin 3) (Fin 3) ℂ ≃ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
      { toFun := fun M => Matrix.of fun i j => M (σ i) (σ j)
        invFun := fun M => Matrix.of fun i j => M (σ.symm i) (σ.symm j)
        left_inv := fun M => by ext i j; simp
        right_inv := fun M => by ext i j; simp
        map_add' := fun _ _ => by ext i j; rfl
        map_smul' := fun _ _ => by ext i j; rfl }
    have hsum_perm : ∀ (T : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ), (∀ k, (T k)ᵀ = T k) →
        T (σ 0) (σ 1) (σ 2) + T (σ 1) (σ 0) (σ 2) + T (σ 2) (σ 0) (σ 1) =
          T 0 1 2 + T 1 0 2 + T 2 0 1 := fun T hTsym => by
      have hsym : ∀ k i j, T k i j = T k j i := fun k i j => by
        have h := congr_fun (congr_fun (hTsym k) j) i
        simpa [Matrix.transpose_apply] using h
      have h021 := hsym 0 2 1; have h120 := hsym 1 2 0; have h210 := hsym 2 1 0
      have h01 : σ 0 ≠ σ 1 := fun e => (by decide : (0 : Fin 3) ≠ 1) (σ.injective e)
      have h02 : σ 0 ≠ σ 2 := fun e => (by decide : (0 : Fin 3) ≠ 2) (σ.injective e)
      have h12 : σ 1 ≠ σ 2 := fun e => (by decide : (1 : Fin 3) ≠ 2) (σ.injective e)
      generalize σ 0 = a at h01 h02; generalize σ 1 = b at h01 h12; generalize σ 2 = c at h02 h12
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        (try exact absurd rfl h01) <;> (try exact absurd rfl h02) <;> (try exact absurd rfl h12)
      · change T 0 1 2 + T 1 0 2 + T 2 0 1 = _; rfl
      · change T 0 2 1 + T 2 0 1 + T 1 0 2 = _; rw [h021]; ring
      · change T 1 0 2 + T 0 1 2 + T 2 1 0 = _; rw [h210]; ring
      · change T 1 2 0 + T 2 1 0 + T 0 1 2 = _; rw [h120, h210]; ring
      · change T 2 0 1 + T 0 2 1 + T 1 2 0 = _; rw [h021, h120]; ring
      · change T 2 1 0 + T 1 2 0 + T 0 2 1 = _; rw [h021, h120, h210]; ring
    let eSol : solOf W ≃ₗ[ℂ] solOf (W.map permMat.toLinearMap) :=
      { toFun := fun T => ⟨fun k => permMat (T.val (σ k)),
          ⟨fun k => ⟨T.val (σ k), T.2.1 (σ k), rfl⟩,
           fun a => T.2.2.1 (σ a),
           fun a b hab => T.2.2.2.1 (σ a) (σ b) (fun e => hab (σ.injective e)),
           by simpa [permMat] using (hsum_perm T.val fun k => hW_sym _ (T.2.1 k)).trans T.2.2.2.2⟩⟩
        invFun := fun T => ⟨fun k => permMat.symm (T.val (σ.symm k)),
          ⟨fun k => by
             dsimp only; rcases T.2.1 (σ.symm k) with ⟨M, hM, hEq⟩
             rw [← hEq]; change permMat.symm (permMat M) ∈ W
             rw [permMat.symm_apply_apply]; exact hM,
           fun a => T.2.2.1 (σ.symm a),
           fun a b hab => T.2.2.2.1 (σ.symm a) (σ.symm b) (fun e => hab (σ.symm.injective e)),
           by
             have hTsym : ∀ k, (T.val k)ᵀ = T.val k := fun k => by
               rcases T.2.1 k with ⟨M, hM, hEq⟩; rw [← hEq]; ext i j
               have h := congr_fun (congr_fun (hW_sym M hM) (σ i)) (σ j)
               simpa [permMat, Matrix.transpose_apply] using h
             have hsum2 := hsum_perm (fun k => permMat.symm (T.val (σ.symm k))) (fun k => by
               ext i j
               have h := congr_fun (congr_fun (hTsym (σ.symm k)) (σ.symm i)) (σ.symm j)
               simpa [permMat, Matrix.transpose_apply] using h)
             have hback : T.val 0 1 2 + T.val 1 0 2 + T.val 2 0 1 = 0 := T.2.2.2.2
             have hsimp : (fun k => permMat.symm (T.val (σ.symm k))) (σ 0) (σ 1) (σ 2) +
                 (fun k => permMat.symm (T.val (σ.symm k))) (σ 1) (σ 0) (σ 2) +
                 (fun k => permMat.symm (T.val (σ.symm k))) (σ 2) (σ 0) (σ 1) =
                 T.val 0 1 2 + T.val 1 0 2 + T.val 2 0 1 := by simp [permMat]
             have hgoal := hsum2.symm.trans (hsimp.trans hback)
             simpa [permMat] using hgoal⟩⟩
        left_inv := fun T => by apply Subtype.ext; ext k i j; simp [permMat]
        right_inv := fun T => by apply Subtype.ext; ext k i j; simp [permMat]
        map_add' := fun _ _ => by apply Subtype.ext; ext k i j; rfl
        map_smul' := fun _ _ => by apply Subtype.ext; ext k i j; rfl }
    exact eSol.finrank_eq
  -- Helper for Case 1 & Case 2 when normalized basis `(m1, m2)` has `(m1 0 0 = 1, m2 0 0 = 0)`!
  have hcase_norm : ∀ (W' : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ))
      (m1 m2 : Matrix (Fin 3) (Fin 3) ℂ),
      (∀ S ∈ W', Sᵀ = S) →
      W' ≤ Submodule.span ℂ (Set.range ![m1, m2]) →
      LinearIndependent ℂ ![m1, m2] →
      m1 0 0 = 1 → m2 0 0 = 0 →
      ((m1 1 1 = 0 ∧ m2 1 1 = 1) ∨ (m2 1 1 = 0 ∧ m2 2 2 = 0)) →
      Module.finrank ℂ (solOf W') ≤ 1 := by
    intro W' m1 m2 hsym' hle_sp hli hm10 hm20 hkind
    let Sspan := Submodule.span ℂ (Set.range ![m1, m2])
    let bS : Module.Basis (Fin 2) ℂ Sspan := Module.Basis.span hli
    have hbS0 : (bS 0 : Matrix (Fin 3) (Fin 3) ℂ) = m1 := by
      change ((Module.Basis.span hli) 0 : Matrix (Fin 3) (Fin 3) ℂ) = m1; rw [Module.Basis.span_apply]; rfl
    have hbS1 : (bS 1 : Matrix (Fin 3) (Fin 3) ℂ) = m2 := by
      change ((Module.Basis.span hli) 1 : Matrix (Fin 3) (Fin 3) ℂ) = m2; rw [Module.Basis.span_apply]; rfl
    let c (T : solOf W') (k : Fin 3) : ℂ := bS.repr ⟨T.val k, hle_sp (T.2.1 k)⟩ 0
    let d (T : solOf W') (k : Fin 3) : ℂ := bS.repr ⟨T.val k, hle_sp (T.2.1 k)⟩ 1
    have hTk : ∀ (T : solOf W') (k : Fin 3), T.val k = c T k • m1 + d T k • m2 := fun T k => by
      have hrep := (bS.sum_repr ⟨T.val k, hle_sp (T.2.1 k)⟩).symm; rw [Fin.sum_univ_two] at hrep
      have hval := congr_arg Subtype.val hrep
      simpa [c, d, hbS0, hbS1] using hval
    -- Map `T ↦ d T 0` is INJECTIVE on `solOf W'`, hence `finrank (solOf W') ≤ 1`!
    let evD0 : solOf W' →ₗ[ℂ] ℂ :=
      { toFun := fun T => d T 0
        map_add' := fun T₁ T₂ => by
          have h1 : (⟨(T₁ + T₂).val 0, hle_sp ((T₁ + T₂).2.1 0)⟩ : Sspan) =
              ⟨T₁.val 0, hle_sp (T₁.2.1 0)⟩ + ⟨T₂.val 0, hle_sp (T₂.2.1 0)⟩ := by apply Subtype.ext; rfl
          change bS.repr _ 1 = bS.repr _ 1 + bS.repr _ 1; rw [h1, map_add]; rfl
        map_smul' := fun α T => by
          have h1 : (⟨(α • T).val 0, hle_sp ((α • T).2.1 0)⟩ : Sspan) =
              α • ⟨T.val 0, hle_sp (T.2.1 0)⟩ := by apply Subtype.ext; rfl
          change bS.repr _ 1 = α * bS.repr _ 1; rw [h1, map_smul]; rfl }
    have hev_inj : Function.Injective evD0 := by
      rw [injective_iff_map_eq_zero]; intro T hd0
      have hd0' : d T 0 = 0 := hd0
      -- `T 0 0 0 = c 0 = 0`, so `T 0 = 0`!
      have hc0 : c T 0 = 0 := by
        have h := T.2.2.1 0; rw [hTk T 0] at h; simpa [hm10, hm20] using h
      have hT0 : T.val 0 = 0 := by rw [hTk T 0, hc0, hd0', zero_smul, zero_smul, add_zero]
      -- From `T 1 0 0 + 2 T 0 0 1 = 0` and `T 2 0 0 + 2 T 0 0 2 = 0`: `c 1 = 0` and `c 2 = 0`!
      have hc1 : c T 1 = 0 := by
        have h := T.2.2.2.1 0 1 (by decide); rw [hT0, hTk T 1] at h; simpa [hm10, hm20] using h
      have hc2 : c T 2 = 0 := by
        have h := T.2.2.2.1 0 2 (by decide); rw [hT0, hTk T 2] at h; simpa [hm10, hm20] using h
      have hT1 : T.val 1 = d T 1 • m2 := by rw [hTk T 1, hc1, zero_smul, zero_add]
      have hT2 : T.val 2 = d T 2 • m2 := by rw [hTk T 2, hc2, zero_smul, zero_add]
      have hd12 : d T 1 = 0 ∧ d T 2 = 0 := by
        rcases hkind with ⟨hm11, hm21⟩ | ⟨hm21, hm22⟩
        · have hd1 : d T 1 = 0 := by have h := T.2.2.1 1; rw [hT1] at h; simpa [hm21] using h
          have hd2 : d T 2 = 0 := by
            have h := T.2.2.2.1 1 2 (by decide); rw [hT1, hT2, hd1, zero_smul] at h; simpa [hm21] using h
          exact ⟨hd1, hd2⟩
        · -- `m2` has zero diagonal (`m2 0 0 = m2 1 1 = m2 2 2 = 0`) and `m2 ≠ 0` (since `m1, m2` LI)!
          by_cases hdone : d T 1 = 0 ∧ d T 2 = 0
          · exact hdone
          · have hm2_sym : m2ᵀ = m2 := by
              by_cases h1 : d T 1 ≠ 0
              · have hmem : m2 ∈ W' := by
                  have h := W'.smul_mem (d T 1)⁻¹ (T.2.1 1)
                  rwa [hT1, smul_smul, inv_mul_cancel₀ h1, one_smul] at h
                exact hsym' m2 hmem
              · push Not at h1
                have h2 : d T 2 ≠ 0 := fun h2' => hdone ⟨h1, h2'⟩
                have hmem : m2 ∈ W' := by
                  have h := W'.smul_mem (d T 2)⁻¹ (T.2.1 2)
                  rwa [hT2, smul_smul, inv_mul_cancel₀ h2, one_smul] at h
                exact hsym' m2 hmem
            have hm2_ne : m2 ≠ 0 := fun h0 => one_ne_zero (Fintype.linearIndependent_iff.mp hli ![0, 1] (by rw [Fin.sum_univ_two]; simp [h0]) 1)
            have h10 : m2 1 0 = m2 0 1 := congr_fun (congr_fun hm2_sym 0) 1
            have h20 : m2 2 0 = m2 0 2 := congr_fun (congr_fun hm2_sym 0) 2
            have h21 : m2 2 1 = m2 1 2 := congr_fun (congr_fun hm2_sym 1) 2
            have hor_off : m2 0 1 ≠ 0 ∨ m2 0 2 ≠ 0 ∨ m2 1 2 ≠ 0 := by
              by_contra hall; push Not at hall; apply hm2_ne; ext i j
              fin_cases i <;> fin_cases j <;> simp [hm20, hm21, hm22, h10, h20, h21, hall.1, hall.2.1, hall.2.2]
            have e1 : d T 1 * m2 0 1 = 0 := by
              have h := T.2.2.2.1 1 0 (by decide); rw [hT0, hT1] at h
              simp only [Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, zero_add, h10] at h; linear_combination h / 2
            have e2 : d T 1 * m2 1 2 = 0 := by
              have h := T.2.2.2.1 1 2 (by decide); rw [hT1, hT2] at h
              simp only [Matrix.smul_apply, smul_eq_mul, hm21, mul_zero, zero_add] at h; linear_combination h / 2
            have e3 : d T 2 * m2 0 2 = 0 := by
              have h := T.2.2.2.1 2 0 (by decide); rw [hT0, hT2] at h
              simp only [Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, zero_add, h20] at h; linear_combination h / 2
            have e4 : d T 2 * m2 1 2 = 0 := by
              have h := T.2.2.2.1 2 1 (by decide); rw [hT1, hT2] at h
              simp only [Matrix.smul_apply, smul_eq_mul, hm22, mul_zero, zero_add, h21] at h; linear_combination h / 2
            have e5 : d T 1 * m2 0 2 + d T 2 * m2 0 1 = 0 := by
              have h := T.2.2.2.2; rw [hT0, hT1, hT2] at h
              simpa only [Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, zero_add] using h
            rcases hor_off with h01 | h02 | h12
            · have hd1 : d T 1 = 0 := (mul_eq_zero.mp e1).resolve_right h01
              rw [hd1, zero_mul, zero_add] at e5
              exact ⟨hd1, (mul_eq_zero.mp e5).resolve_right h01⟩
            · have hd2 : d T 2 = 0 := (mul_eq_zero.mp e3).resolve_right h02
              rw [hd2, zero_mul, add_zero] at e5
              exact ⟨(mul_eq_zero.mp e5).resolve_right h02, hd2⟩
            · exact ⟨(mul_eq_zero.mp e2).resolve_right h12, (mul_eq_zero.mp e4).resolve_right h12⟩
      apply Subtype.ext; funext k; fin_cases k
      · change T.val 0 = 0; exact hT0
      · change T.val 1 = 0; rw [hT1, hd12.1, zero_smul]
      · change T.val 2 = 0; rw [hT2, hd12.2, zero_smul]
    have hle := LinearMap.finrank_le_finrank_of_injective hev_inj
    simpa using hle
  -- Now project `W` onto its diagonal `π_diag : W →ₗ (Fin 3 → ℂ)` and split on `dim (range π_diag) ∈ {0, 1, 2}`!
  let πdiag : W →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun S i => S.val i i
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hr_le2 : Module.finrank ℂ (LinearMap.range πdiag) ≤ 2 :=
    (LinearMap.finrank_range_le πdiag).trans hW_dim
  by_cases hr0 : Module.finrank ℂ (LinearMap.range πdiag) = 0
  · -- **Case 3 (`r_diag = 0`)**: every `S ∈ W` has `S 0 0 = S 1 1 = S 2 2 = 0`!
    have hdiag0 : ∀ S ∈ W, ∀ i : Fin 3, S i i = 0 := fun S hS i => by
      have hbot : LinearMap.range πdiag = ⊥ := Submodule.finrank_eq_zero.mp hr0
      have h0 : πdiag ⟨S, hS⟩ = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ ⟨⟨S, hS⟩, rfl⟩)
      exact congr_fun h0 i
    let E12 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, 1, 0]]
    let E02 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 0, 1], ![0, 0, 0], ![1, 0, 0]]
    let E01 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]]
    have hE_li : LinearIndependent ℂ ![E12, E02, E01] := by
      rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_three] at hg
      have h0 := congr_fun (congr_fun hg 1) 2
      have h1 := congr_fun (congr_fun hg 0) 2
      have h2 := congr_fun (congr_fun hg 0) 1
      simp only [E12, E02, E01, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Matrix.zero_apply, mul_zero, mul_one, zero_add, add_zero] at h0 h1 h2
      intro i; fin_cases i; exact h0; exact h1; exact h2
    -- For every `T ∈ solOf W`: `T 0 = (T 0 1 2) • E12`, `T 1 = (T 1 0 2) • E02`, `T 2 = (T 2 0 1) • E01`!
    have hT_form : ∀ T : solOf W,
        T.val 0 = (T.val 0 1 2) • E12 ∧ T.val 1 = (T.val 1 0 2) • E02 ∧ T.val 2 = (T.val 2 0 1) • E01 := fun T => by
      have hs : ∀ k i j, T.val k j i = T.val k i j := fun k i j => by
        have h := congr_fun (congr_fun (hW_sym _ (T.2.1 k)) i) j
        simpa [Matrix.transpose_apply] using h
      have hd0 := hdiag0 _ (T.2.1 0); have hd1 := hdiag0 _ (T.2.1 1); have hd2 := hdiag0 _ (T.2.1 2)
      have e001 : T.val 0 0 1 = 0 := by have h := T.2.2.2.1 0 1 (by decide); rw [hd1 0, zero_add] at h; linear_combination h / 2
      have e002 : T.val 0 0 2 = 0 := by have h := T.2.2.2.1 0 2 (by decide); rw [hd2 0, zero_add] at h; linear_combination h / 2
      have e110 : T.val 1 1 0 = 0 := by have h := T.2.2.2.1 1 0 (by decide); rw [hd0 1, zero_add] at h; linear_combination h / 2
      have e112 : T.val 1 1 2 = 0 := by have h := T.2.2.2.1 1 2 (by decide); rw [hd2 1, zero_add] at h; linear_combination h / 2
      have e220 : T.val 2 2 0 = 0 := by have h := T.2.2.2.1 2 0 (by decide); rw [hd0 2, zero_add] at h; linear_combination h / 2
      have e221 : T.val 2 2 1 = 0 := by have h := T.2.2.2.1 2 1 (by decide); rw [hd1 2, zero_add] at h; linear_combination h / 2
      refine ⟨?_, ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [E12, hd0, e001, e002, hs 0 0 1, hs 0 0 2, hs 0 1 2]
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [E02, hd1, e110, e112, hs 1 1 0, hs 1 0 2, hs 1 1 2]
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [E01, hd2, e220, e221, hs 2 0 1, hs 2 2 0, hs 2 2 1]
    -- Since `dim W ≤ 2`, at least one of `E12, E02, E01` is NOT in `W`!
    have hnot_all : E12 ∉ W ∨ E02 ∉ W ∨ E01 ∉ W := by
      by_contra hall; push Not at hall
      have hle : Submodule.span ℂ (Set.range ![E12, E02, E01]) ≤ W := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i; exact hall.1; exact hall.2.1; exact hall.2.2
      have h3 := (Submodule.finrank_mono hle).trans hW_dim
      rw [finrank_span_eq_card hE_li, Fintype.card_fin] at h3; omega
    -- Pick a linear functional on `solOf W` that is injective (`T ↦ T 1 0 2` if `E12 ∉ W`, `T ↦ T 0 1 2` otherwise)!
    rcases hnot_all with h12 | h02 | h01
    · let ev : solOf W →ₗ[ℂ] ℂ := { toFun := fun T => T.val 1 0 2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hinj : Function.Injective ev := by
        rw [injective_iff_map_eq_zero]; intro T h1
        have h1' : T.val 1 0 2 = 0 := h1
        have h0 : T.val 0 1 2 = 0 := by
          by_contra hne; apply h12
          have hmem : (T.val 0 1 2) • E12 ∈ W := (hT_form T).1 ▸ T.2.1 0
          have hm := W.smul_mem (T.val 0 1 2)⁻¹ hmem
          rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hm
        have h2 : T.val 2 0 1 = 0 := by have := T.2.2.2.2; rw [h0, h1'] at this; linear_combination this
        apply Subtype.ext; funext k; fin_cases k
        · change T.val 0 = 0; rw [(hT_form T).1, h0, zero_smul]
        · change T.val 1 = 0; rw [(hT_form T).2.1, h1', zero_smul]
        · change T.val 2 = 0; rw [(hT_form T).2.2, h2, zero_smul]
      simpa using LinearMap.finrank_le_finrank_of_injective hinj
    · let ev : solOf W →ₗ[ℂ] ℂ := { toFun := fun T => T.val 0 1 2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hinj : Function.Injective ev := by
        rw [injective_iff_map_eq_zero]; intro T h0
        have h0' : T.val 0 1 2 = 0 := h0
        have h1 : T.val 1 0 2 = 0 := by
          by_contra hne; apply h02
          have hmem : (T.val 1 0 2) • E02 ∈ W := (hT_form T).2.1 ▸ T.2.1 1
          have hm := W.smul_mem (T.val 1 0 2)⁻¹ hmem
          rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hm
        have h2 : T.val 2 0 1 = 0 := by have := T.2.2.2.2; rw [h0', h1] at this; linear_combination this
        apply Subtype.ext; funext k; fin_cases k
        · change T.val 0 = 0; rw [(hT_form T).1, h0', zero_smul]
        · change T.val 1 = 0; rw [(hT_form T).2.1, h1, zero_smul]
        · change T.val 2 = 0; rw [(hT_form T).2.2, h2, zero_smul]
      simpa using LinearMap.finrank_le_finrank_of_injective hinj
    · let ev : solOf W →ₗ[ℂ] ℂ := { toFun := fun T => T.val 0 1 2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hinj : Function.Injective ev := by
        rw [injective_iff_map_eq_zero]; intro T h0
        have h0' : T.val 0 1 2 = 0 := h0
        have h2 : T.val 2 0 1 = 0 := by
          by_contra hne; apply h01
          have hmem : (T.val 2 0 1) • E01 ∈ W := (hT_form T).2.2 ▸ T.2.1 2
          have hm := W.smul_mem (T.val 2 0 1)⁻¹ hmem
          rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hm
        have h1 : T.val 1 0 2 = 0 := by have := T.2.2.2.2; rw [h0', h2] at this; linear_combination this
        apply Subtype.ext; funext k; fin_cases k
        · change T.val 0 = 0; rw [(hT_form T).1, h0', zero_smul]
        · change T.val 1 = 0; rw [(hT_form T).2.1, h1, zero_smul]
        · change T.val 2 = 0; rw [(hT_form T).2.2, h2, zero_smul]
      simpa using LinearMap.finrank_le_finrank_of_injective hinj
  · by_cases hr1 : Module.finrank ℂ (LinearMap.range πdiag) = 1
    · -- **Case 2 (`r_diag = 1`)**: pick `S₁ ∈ W` and `i₀ : Fin 3` with `S₁ i₀ i₀ ≠ 0`, swap `i₀ ↔ 0`!
      have hne : LinearMap.range πdiag ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hr1; omega
      obtain ⟨v, ⟨⟨S₁, hS₁⟩, hv_eq⟩, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hex_i0 : ∃ i₀ : Fin 3, S₁ i₀ i₀ ≠ 0 := by
        by_contra hall; push Not at hall; apply hv_ne; rw [← hv_eq]; ext i; exact hall i
      rcases hex_i0 with ⟨i₀, hi₀⟩
      let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 i₀
      let permMat : Matrix (Fin 3) (Fin 3) ℂ ≃ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
        { toFun := fun M => Matrix.of fun i j => M (σ i) (σ j)
          invFun := fun M => Matrix.of fun i j => M (σ.symm i) (σ.symm j)
          left_inv := fun M => by ext i j; simp
          right_inv := fun M => by ext i j; simp
          map_add' := fun _ _ => by ext i j; rfl
          map_smul' := fun _ _ => by ext i j; rfl }
      rw [hperm_eq σ]
      let W' := W.map permMat.toLinearMap
      have hW'_sym : ∀ S ∈ W', Sᵀ = S := by
        rintro _ ⟨M, hM, rfl⟩; ext i j
        have h := congr_fun (congr_fun (hW_sym M hM) (σ i)) (σ j)
        simpa [permMat, Matrix.transpose_apply] using h
      let m1 : Matrix (Fin 3) (Fin 3) ℂ := (S₁ i₀ i₀)⁻¹ • permMat S₁
      have hm1_mem : m1 ∈ W' := W'.smul_mem _ ⟨S₁, hS₁, rfl⟩
      have hm1_00 : m1 0 0 = 1 := by simp [m1, permMat, σ, inv_mul_cancel₀ hi₀]
      have hW'_dim : Module.finrank ℂ W' ≤ 2 := by rw [LinearEquiv.finrank_map_eq]; exact hW_dim
      -- If `dim W' = 1`, `solOf W' = ⊥` (dim 0 ≤ 1)! If `dim W' = 2`, pick `0 ≠ m2 ∈ ker (diag on W')`!
      by_cases hdim1 : Module.finrank ℂ W' ≤ 1
      · have hW'_eq : W' = Submodule.span ℂ ({m1} : Set _) := by
          have hm1_ne : m1 ≠ 0 := fun h0 => one_ne_zero (by rw [← hm1_00, h0]; rfl)
          exact (Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hm1_mem))
            (by rw [finrank_span_singleton hm1_ne]; exact hdim1)).symm
        have hbot : solOf W' = ⊥ := by
          rw [Submodule.eq_bot_iff]; intro T hT
          have hget : ∀ k : Fin 3, ∃ α : ℂ, T k = α • m1 := fun k => by
            have hm : T k ∈ Submodule.span ℂ ({m1} : Set _) := hW'_eq ▸ hT.1 k
            rw [Submodule.mem_span_singleton] at hm; rcases hm with ⟨α, hα⟩; exact ⟨α, hα.symm⟩
          choose α hα using hget
          have ha0 : α 0 = 0 := by have h := hT.2.1 0; rw [hα 0] at h; simpa [hm1_00] using h
          have ha1 : α 1 = 0 := by have h := hT.2.2.1 0 1 (by decide); rw [hα 0, hα 1, ha0] at h; simpa [hm1_00] using h
          have ha2 : α 2 = 0 := by have h := hT.2.2.1 0 2 (by decide); rw [hα 0, hα 2, ha0] at h; simpa [hm1_00] using h
          ext k i j; fin_cases k <;> simp [hα, ha0, ha1, ha2]
        rw [hbot, finrank_bot]; omega
      · -- `dim W' = 2` and `dim (range πdiag) = 1`, so `dim (ker πdiag) = 1`: pick nonzero `m2 ∈ W'` with zero diagonal!
        have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker πdiag) := by
          have hrn := LinearMap.finrank_range_add_finrank_ker πdiag
          have hW2 : Module.finrank ℂ W = 2 := by
            have h := LinearEquiv.finrank_map_eq permMat W
            change Module.finrank ℂ W' = Module.finrank ℂ W at h; omega
          omega
        have hker_ne : LinearMap.ker πdiag ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hker_pos; omega
        obtain ⟨⟨M2, hM2⟩, hM2_ker, hM2_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
        let m2 : Matrix (Fin 3) (Fin 3) ℂ := permMat M2
        have hm2_mem : m2 ∈ W' := ⟨M2, hM2, rfl⟩
        have hm2_diag : ∀ i : Fin 3, m2 i i = 0 := fun i => congr_fun hM2_ker (σ i)
        have hm2_ne : m2 ≠ 0 := fun h0 => hM2_ne (Subtype.ext (permMat.injective (by simpa [m2] using h0)))
        have hli : LinearIndependent ℂ ![m1, m2] := by
          rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
          have hg0 : g 0 = 0 := by simpa [hm1_00, hm2_diag 0] using congr_fun (congr_fun hg 0) 0
          rw [hg0, zero_smul, zero_add] at hg
          have hg1 : g 1 = 0 := (smul_eq_zero.mp hg).resolve_right hm2_ne
          intro i; fin_cases i; exact hg0; exact hg1
        have hW'_le : W' ≤ Submodule.span ℂ (Set.range ![m1, m2]) := by
          have hle : Submodule.span ℂ (Set.range ![m1, m2]) ≤ W' := by
            rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i; exact hm1_mem; exact hm2_mem
          have heq := Submodule.eq_of_le_of_finrank_le hle (by rw [finrank_span_eq_card hli, Fintype.card_fin]; exact hW'_dim)
          exact heq.symm.le
        exact hcase_norm W' m1 m2 hW'_sym hW'_le hli hm1_00 (hm2_diag 0) (Or.inr ⟨hm2_diag 1, hm2_diag 2⟩)
    · -- **Case 1 (`r_diag = 2`)**: pick two coordinates `(i₀, i₁)` where `range πdiag` projects surjectively onto `ℂ²`!
      have hr2 : Module.finrank ℂ (LinearMap.range πdiag) = 2 := by omega
      have hW2 : Module.finrank ℂ W = 2 := by
        have := LinearMap.finrank_range_le πdiag; omega
      let bD : Module.Basis (Fin 2) ℂ (LinearMap.range πdiag) := Module.finBasisOfFinrankEq ℂ _ hr2
      let v0 : Fin 3 → ℂ := (bD 0).val
      let v1 : Fin 3 → ℂ := (bD 1).val
      -- At least one of the three `2 × 2` determinants `(0,1), (0,2), (1,2)` of `[v0; v1]` is nonzero!
      have hex_pair : ∃ i₀ i₁ : Fin 3, i₀ ≠ i₁ ∧ v0 i₀ * v1 i₁ - v0 i₁ * v1 i₀ ≠ 0 := by
        by_contra hall; push Not at hall
        have hv0_ne : v0 ≠ 0 := fun h0 => one_ne_zero (Fintype.linearIndependent_iff.mp bD.linearIndependent ![1, 0] (by rw [Fin.sum_univ_two]; exact Subtype.ext (by simp [v0, h0])) 0)
        have hex_i : ∃ i₀ : Fin 3, v0 i₀ ≠ 0 := by by_contra h; push Not at h; exact hv0_ne (funext h)
        rcases hex_i with ⟨i₀, hi₀⟩
        have hdep : (v1 i₀) • bD 0 - (v0 i₀) • bD 1 = 0 := by
          apply Subtype.ext; ext j
          change v1 i₀ * v0 j - v0 i₀ * v1 j = 0
          by_cases hj : i₀ = j
          · subst hj; ring
          · have h := hall i₀ j hj; linear_combination -h
        have hz := Fintype.linearIndependent_iff.mp bD.linearIndependent ![v1 i₀, -v0 i₀]
          (by rw [Fin.sum_univ_two]; simpa [sub_eq_add_neg] using hdep) 1
        exact hi₀ (neg_eq_zero.mp (by simpa using hz))
      rcases hex_pair with ⟨i₀, i₁, hne01, hdet_ne⟩
      -- Build permutation `σ : Equiv.Perm (Fin 3)` sending `0 ↦ i₀`, `1 ↦ i₁`!
      let σ1 : Equiv.Perm (Fin 3) := Equiv.swap 0 i₀
      let j1 : Fin 3 := σ1.symm i₁
      have hj1_ne0 : j1 ≠ 0 := fun h0 => hne01 (by
        have := congr_arg σ1 h0; simp only [j1, Equiv.apply_symm_apply, σ1, Equiv.swap_apply_left] at this; exact this.symm)
      let σ : Equiv.Perm (Fin 3) := (Equiv.swap 1 j1).trans σ1
      have hσ0 : σ 0 = i₀ := by
        simp only [σ, Equiv.trans_apply]
        have hsw : Equiv.swap (1 : Fin 3) j1 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hj1_ne0.symm
        rw [hsw]; exact Equiv.swap_apply_left 0 i₀
      have hσ1 : σ 1 = i₁ := by
        simp only [σ, Equiv.trans_apply, Equiv.swap_apply_left, j1, Equiv.apply_symm_apply]
      let permMat : Matrix (Fin 3) (Fin 3) ℂ ≃ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
        { toFun := fun M => Matrix.of fun i j => M (σ i) (σ j)
          invFun := fun M => Matrix.of fun i j => M (σ.symm i) (σ.symm j)
          left_inv := fun M => by ext i j; simp
          right_inv := fun M => by ext i j; simp
          map_add' := fun _ _ => by ext i j; rfl
          map_smul' := fun _ _ => by ext i j; rfl }
      rw [hperm_eq σ]
      let W' := W.map permMat.toLinearMap
      have hW'_sym : ∀ S ∈ W', Sᵀ = S := by
        rintro _ ⟨M, hM, rfl⟩; ext i j
        have h := congr_fun (congr_fun (hW_sym M hM) (σ i)) (σ j)
        simpa [permMat, Matrix.transpose_apply] using h
      obtain ⟨⟨M0, hM0⟩, hM0_eq⟩ := (bD 0).2
      obtain ⟨⟨M1, hM1⟩, hM1_eq⟩ := (bD 1).2
      let A0 : Matrix (Fin 3) (Fin 3) ℂ := permMat M0
      let A1 : Matrix (Fin 3) (Fin 3) ℂ := permMat M1
      have hA0_0 : A0 0 0 = v0 i₀ := by change M0 (σ 0) (σ 0) = v0 i₀; rw [hσ0]; exact congr_fun hM0_eq i₀
      have hA0_1 : A0 1 1 = v0 i₁ := by change M0 (σ 1) (σ 1) = v0 i₁; rw [hσ1]; exact congr_fun hM0_eq i₁
      have hA1_0 : A1 0 0 = v1 i₀ := by change M1 (σ 0) (σ 0) = v1 i₀; rw [hσ0]; exact congr_fun hM1_eq i₀
      have hA1_1 : A1 1 1 = v1 i₁ := by change M1 (σ 1) (σ 1) = v1 i₁; rw [hσ1]; exact congr_fun hM1_eq i₁
      let Δ : ℂ := v0 i₀ * v1 i₁ - v0 i₁ * v1 i₀
      have hΔ : Δ ≠ 0 := hdet_ne
      let m1 : Matrix (Fin 3) (Fin 3) ℂ := Δ⁻¹ • (v1 i₁ • A0 - v0 i₁ • A1)
      let m2 : Matrix (Fin 3) (Fin 3) ℂ := Δ⁻¹ • (-v1 i₀ • A0 + v0 i₀ • A1)
      have hm1_mem : m1 ∈ W' := W'.smul_mem _ (W'.sub_mem (W'.smul_mem _ ⟨M0, hM0, rfl⟩) (W'.smul_mem _ ⟨M1, hM1, rfl⟩))
      have hm2_mem : m2 ∈ W' := W'.smul_mem _ (W'.add_mem (W'.smul_mem _ ⟨M0, hM0, rfl⟩) (W'.smul_mem _ ⟨M1, hM1, rfl⟩))
      have hm1_00 : m1 0 0 = 1 := by
        simp only [m1, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hA0_0, hA1_0]
        have heq : v1 i₁ * v0 i₀ - v0 i₁ * v1 i₀ = Δ := by dsimp [Δ]; ring
        rw [heq]; exact inv_mul_cancel₀ hΔ
      have hm1_11 : m1 1 1 = 0 := by simp only [m1, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hA0_1, hA1_1]; ring
      have hm2_00 : m2 0 0 = 0 := by simp only [m2, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hA0_0, hA1_0]; ring
      have hm2_11 : m2 1 1 = 1 := by
        simp only [m2, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hA0_1, hA1_1]
        have heq : -v1 i₀ * v0 i₁ + v0 i₀ * v1 i₁ = Δ := by dsimp [Δ]; ring
        rw [heq]; exact inv_mul_cancel₀ hΔ
      have hli : LinearIndependent ℂ ![m1, m2] := by
        rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
        have hg0 : g 0 = 0 := by simpa [hm1_00, hm2_00] using congr_fun (congr_fun hg 0) 0
        have hg1 : g 1 = 0 := by simpa [hm1_11, hm2_11] using congr_fun (congr_fun hg 1) 1
        intro i; fin_cases i; exact hg0; exact hg1
      have hW'_le : W' ≤ Submodule.span ℂ (Set.range ![m1, m2]) := by
        have hle : Submodule.span ℂ (Set.range ![m1, m2]) ≤ W' := by
          rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i; exact hm1_mem; exact hm2_mem
        have hW'_dim : Module.finrank ℂ W' = 2 := by rw [LinearEquiv.finrank_map_eq, hW2]
        exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_eq_card hli, Fintype.card_fin, hW'_dim])).symm.le
      exact hcase_norm W' m1 m2 hW'_sym hW'_le hli hm1_00 hm2_00 (Or.inl ⟨hm1_11, hm2_11⟩)

set_option maxHeartbeats 800000 in
/-- **Step 1 of `so₃ · V ≤ 5` Classification**:
    For ANY two `3 × 3` matrices `M₁, M₂`, the space
    `{ X ∈ M₃(ℂ) : ∀ x ∈ ℂ³, skewMat3 x * X ∈ so₃ ⊔ span {M₁, M₂} }` has dimension `≤ 2`! -/
private lemma so3_mul_mem_so3_sup_span2_dim_le_two (M₁ M₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    let so3Sp : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) :=
      Submodule.span ℂ {A | ∃ x : Qudit 3, A = skewMat3_r4 x}
    let U : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) :=
      { carrier := {X | ∀ x : Qudit 3, skewMat3_r4 x * X ∈ so3Sp ⊔ Submodule.span ℂ ({M₁, M₂} : Set _)}
        add_mem' := fun {X₁ X₂} h1 h2 x => by rw [Matrix.mul_add]; exact Submodule.add_mem _ (h1 x) (h2 x)
        zero_mem' := fun x => by rw [Matrix.mul_zero]; exact Submodule.zero_mem _
        smul_mem' := fun α {X} hX x => by rw [Matrix.mul_smul]; exact Submodule.smul_mem _ α (hX x) }
    Module.finrank ℂ U ≤ 2 := by
  classical
  intro so3Sp U
  let symPart : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
    { toFun := fun M => M + Mᵀ
      map_add' := fun _ _ => by simp [Matrix.transpose_add]; abel
      map_smul' := fun _ _ => by simp [Matrix.transpose_smul] }
  have hsym_so3 : ∀ A ∈ so3Sp, symPart A = 0 := fun A hA => by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
    · rintro _ ⟨x, rfl⟩; change skewMat3_r4 x + (skewMat3_r4 x)ᵀ = 0; rw [skewMat3_r4_transpose, add_neg_cancel]
    · simp
    · intro _ _ _ _ h1 h2; rw [map_add, h1, h2, add_zero]
    · intro _ _ _ h1; rw [map_smul, h1, smul_zero]
  let W : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) :=
    Submodule.span ℂ (Set.range ![symPart M₁, symPart M₂])
  have hW_sym : ∀ S ∈ W, Sᵀ = S := fun S hS => by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hS
    · rintro _ ⟨i, rfl⟩; fin_cases i
      · change (M₁ + M₁ᵀ)ᵀ = M₁ + M₁ᵀ; rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
      · change (M₂ + M₂ᵀ)ᵀ = M₂ + M₂ᵀ; rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
    · simp
    · intro _ _ _ _ h1 h2; rw [Matrix.transpose_add, h1, h2]
    · intro _ _ _ h1; rw [Matrix.transpose_smul, h1]
  have hW_dim : Module.finrank ℂ W ≤ 2 := by
    have hcard : (Set.range ![symPart M₁, symPart M₂]).toFinset.card ≤ 2 := by
      rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)
    exact (finrank_span_le_card (Set.range ![symPart M₁, symPart M₂])).trans hcard
  -- Map `symTriple : U →ₗ solSub` sending `X ↦ (k ↦ symPart (skewMat3 e_k * X))`!
  let solSub : Submodule ℂ (Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) :=
    { carrier := { T | (∀ k, T k ∈ W) ∧ (∀ a, T a a a = 0) ∧
        (∀ a b, a ≠ b → T b a a + 2 * T a a b = 0) ∧ (T 0 1 2 + T 1 0 2 + T 2 0 1 = 0) }
      add_mem' := fun {T₁ T₂} h1 h2 =>
        ⟨fun k => W.add_mem (h1.1 k) (h2.1 k), fun a => by simp [h1.2.1 a, h2.2.1 a],
         fun a b hab => by simp only [Pi.add_apply, Matrix.add_apply]; linear_combination h1.2.2.1 a b hab + h2.2.2.1 a b hab,
         by simp only [Pi.add_apply, Matrix.add_apply]; linear_combination h1.2.2.2 + h2.2.2.2⟩
      zero_mem' := ⟨fun _ => W.zero_mem, fun _ => rfl, fun _ _ _ => by simp, by simp⟩
      smul_mem' := fun α {T} h1 =>
        ⟨fun k => W.smul_mem α (h1.1 k), fun a => by simp [h1.2.1 a],
         fun a b hab => by simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]; linear_combination α * h1.2.2.1 a b hab,
         by simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]; linear_combination α * h1.2.2.2⟩ }
  have hsym_memW : ∀ (X : U) (k : Fin 3), symPart (skewMat3_r4 (Pi.single k 1) * X.val) ∈ W := fun X k => by
    have hm := X.2 (Pi.single k 1)
    rcases Submodule.mem_sup.mp hm with ⟨A, hA, B, hB, hsum⟩
    rw [← hsum, map_add, hsym_so3 A hA, zero_add]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hB
    · rintro M (rfl | rfl)
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
    · simp
    · intro _ _ _ _ h1 h2; rw [map_add]; exact W.add_mem h1 h2
    · intro _ _ _ h1; rw [map_smul]; exact W.smul_mem _ h1
  have hsym_apply : ∀ (M : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3),
      symPart M i j = M i j + M j i := fun _ _ _ => rfl
  have hskew_mul : ∀ (k : Fin 3) (M : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3),
      (skewMat3_r4 (Pi.single k 1) * M) i j =
        ∑ l : Fin 3, skewMat3_r4 (Pi.single k 1) i l * M l j := fun _ _ _ _ => rfl
  let symTriple : U →ₗ[ℂ] solSub :=
    { toFun := fun X => ⟨fun k => symPart (skewMat3_r4 (Pi.single k 1) * X.val),
        ⟨hsym_memW X,
         fun a => by
           dsimp only; rw [hsym_apply, hskew_mul]
           fin_cases a <;> simp [Fin.sum_univ_three, skewMat3_r4],
         fun a b hab => by
           dsimp only; rw [hsym_apply, hsym_apply, hskew_mul, hskew_mul, hskew_mul]
           fin_cases a <;> fin_cases b <;> (try exact absurd rfl hab) <;>
             (simp [Fin.sum_univ_three, skewMat3_r4]; ring),
         by
           dsimp only; rw [hsym_apply, hsym_apply, hsym_apply, hskew_mul, hskew_mul, hskew_mul, hskew_mul, hskew_mul, hskew_mul]
           simp [Fin.sum_univ_three, skewMat3_r4]; ring⟩⟩
      map_add' := fun _ _ => by apply Subtype.ext; ext k i j; simp [Matrix.mul_add]
      map_smul' := fun _ _ => by apply Subtype.ext; ext k i j; simp }
  -- Show `finrank (ker symTriple) ≤ 1` (every `X ∈ ker symTriple` is a scalar multiple of `1`)!
  have hker_le1 : Module.finrank ℂ (LinearMap.ker symTriple) ≤ 1 := by
    let ev00 : LinearMap.ker symTriple →ₗ[ℂ] ℂ :=
      { toFun := fun X => X.val.val 0 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective ev00 := by
      rw [injective_iff_map_eq_zero]; intro ⟨⟨X, hXU⟩, hXker⟩ h00
      have h0 : ∀ k i j : Fin 3, (symPart (skewMat3_r4 (Pi.single k 1) * X)) i j = 0 := fun k i j =>
        congr_fun (congr_fun (congr_fun (congr_arg Subtype.val hXker) k) i) j
      have e0_11 := h0 0 1 1; have e0_22 := h0 0 2 2; have e0_01 := h0 0 0 1
      have e0_02 := h0 0 0 2; have e0_12 := h0 0 1 2
      have e1_22 := h0 1 2 2; have e1_12 := h0 1 1 2; have e1_02 := h0 1 0 2
      rw [hsym_apply, hskew_mul] at e0_11 e0_22 e1_22
      rw [hsym_apply, hskew_mul, hskew_mul] at e0_01 e0_02 e0_12 e1_12 e1_02
      simp [Fin.sum_univ_three, skewMat3_r4] at e0_11 e0_22 e0_01 e0_02 e0_12 e1_22 e1_12 e1_02
      have hX00 : X 0 0 = 0 := h00
      have hX21 : X 2 1 = 0 := e0_11
      have hX12 : X 1 2 = 0 := e0_22
      have hX20 : X 2 0 = 0 := e0_01
      have hX10 : X 1 0 = 0 := e0_02
      have hX02 : X 0 2 = 0 := e1_22
      have hX01 : X 0 1 = 0 := e1_12
      have hX22 : X 2 2 = 0 := by linear_combination e1_02 + hX00
      have hX11 : X 1 1 = 0 := by linear_combination e0_12 + hX22
      apply Subtype.ext; apply Subtype.ext; ext i j
      fin_cases i <;> fin_cases j
      · exact hX00
      · exact hX01
      · exact hX02
      · exact hX10
      · exact hX11
      · exact hX12
      · exact hX20
      · exact hX21
      · exact hX22
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  have hrng_le1 : Module.finrank ℂ (LinearMap.range symTriple) ≤ 1 :=
    (Submodule.finrank_mono (le_top : LinearMap.range symTriple ≤ ⊤)).trans
      ((finrank_top ℂ solSub).le.trans (symTriple_sol_dim_le_one W hW_sym hW_dim))
  have hrn := LinearMap.finrank_range_add_finrank_ker symTriple
  omega

/-- **Step 2 of `so₃ · V ≤ 5` Classification**:
    For ANY invertible `P, Q ∈ GL₃(ℂ)`, `span { A * P⁻¹ * B * Q⁻¹ | A, B ∈ so₃ } = ⊤` (dimension 9)! -/
private lemma so3_mul_P_so3_eq_top (P Q : Matrix (Fin 3) (Fin 3) ℂ) (hP : IsUnit P.det) (hQ : IsUnit Q.det) :
    Submodule.span ℂ {M : Matrix (Fin 3) (Fin 3) ℂ |
      ∃ x y : Qudit 3, M = skewMat3_r4 x * (P⁻¹ * skewMat3_r4 y * Q⁻¹)} = ⊤ := by
  classical
  let S := Submodule.span ℂ {M : Matrix (Fin 3) (Fin 3) ℂ |
    ∃ x y : Qudit 3, M = skewMat3_r4 x * (P⁻¹ * skewMat3_r4 y * Q⁻¹)}
  by_contra hne
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl S
  have hC_ne : C ≠ ⊥ := fun hb => hne (by have htop := hC.sup_eq_top; rw [hb, sup_bot_eq] at htop; exact htop)
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
  let bC := Module.finBasis ℂ C
  have hex_i : ∃ i, bC.repr ⟨c, hc_mem⟩ i ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : bC.repr ⟨c, hc_mem⟩ = 0 := Finsupp.ext fun i => hall i
    have hc0 : (⟨c, hc_mem⟩ : C) = 0 := bC.repr.injective (h0.trans (map_zero bC.repr).symm)
    exact hc_ne (congr_arg Subtype.val hc0)
  rcases hex_i with ⟨i, hi⟩
  let φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] ℂ :=
    bC.coord i ∘ₗ LinearMap.snd ℂ S C ∘ₗ (Submodule.prodEquivOfIsCompl S C hC).symm.toLinearMap
  have hφ_c : φ c ≠ 0 := by
    have hpr : (Submodule.prodEquivOfIsCompl S C hC).symm c = (0, ⟨c, hc_mem⟩) :=
      (Submodule.prodEquivOfIsCompl S C hC).injective (by rw [LinearEquiv.apply_symm_apply]; simp)
    change bC.coord i ((LinearMap.snd ℂ S C) ((Submodule.prodEquivOfIsCompl S C hC).symm c)) ≠ 0
    rw [hpr, LinearMap.snd_apply, Module.Basis.coord_apply]; exact hi
  have hφ_S : ∀ M ∈ S, φ M = 0 := fun M hM => by
    have hpr : (Submodule.prodEquivOfIsCompl S C hC).symm M = (⟨M, hM⟩, 0) :=
      (Submodule.prodEquivOfIsCompl S C hC).injective (by rw [LinearEquiv.apply_symm_apply]; simp)
    change bC.coord i ((LinearMap.snd ℂ S C) ((Submodule.prodEquivOfIsCompl S C hC).symm M)) = 0
    rw [hpr, LinearMap.snd_apply, map_zero]
  -- Represent `φ(M) = trace (X * M)` with `X i j := φ (E_{j, i})`!
  let X : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => φ (Matrix.single j i 1)
  have hφ_tr : ∀ M : Matrix (Fin 3) (Fin 3) ℂ, φ M = (X * M).trace := fun M => by
    have hM_exp : M = ∑ a : Fin 3, ∑ b : Fin 3, M a b • Matrix.single a b (1 : ℂ) := by
      ext a' b'
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single a']
      · rw [Finset.sum_eq_single b']
        · simp
        · intro b _ hb; simp [hb]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    conv_lhs => rw [hM_exp, map_sum]
    simp_rw [map_sum, map_smul, smul_eq_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, X, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
  -- For EVERY `x, y`, `trace(skewMat3 x * (P⁻¹ * skewMat3 y * Q⁻¹ * X)) = 0`!
  -- Thus `P⁻¹ * skewMat3 y * Q⁻¹ * X` is symmetric for EVERY `y`!
  have hsym_all : ∀ y : Qudit 3, (P⁻¹ * skewMat3_r4 y * Q⁻¹ * X)ᵀ = P⁻¹ * skewMat3_r4 y * Q⁻¹ * X := fun y => by
    let Z : Matrix (Fin 3) (Fin 3) ℂ := P⁻¹ * skewMat3_r4 y * Q⁻¹ * X
    have htr0 : ∀ x : Qudit 3, (skewMat3_r4 x * Z).trace = 0 := fun x => by
      have h1 := hφ_S (skewMat3_r4 x * (P⁻¹ * skewMat3_r4 y * Q⁻¹)) (Submodule.subset_span ⟨x, y, rfl⟩)
      rw [hφ_tr] at h1
      have hcyc : (skewMat3_r4 x * Z).trace = (X * (skewMat3_r4 x * (P⁻¹ * skewMat3_r4 y * Q⁻¹))).trace := by
        have hassoc : skewMat3_r4 x * Z = (skewMat3_r4 x * (P⁻¹ * skewMat3_r4 y * Q⁻¹)) * X := by
          simp only [Z, Matrix.mul_assoc]
        rw [hassoc, Matrix.trace_mul_comm]
      exact hcyc.trans h1
    have h0 := htr0 ![1, 0, 0]; have h1 := htr0 ![0, 1, 0]; have h2 := htr0 ![0, 0, 1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, skewMat3_r4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      neg_zero, zero_mul, one_mul, neg_mul, zero_add, add_zero] at h0 h1 h2
    ext a b; fin_cases a <;> fin_cases b
    · rfl
    · change Z 1 0 = Z 0 1; linear_combination -h2
    · change Z 2 0 = Z 0 2; linear_combination h1
    · change Z 0 1 = Z 1 0; linear_combination h2
    · rfl
    · change Z 2 1 = Z 1 2; linear_combination -h0
    · change Z 0 2 = Z 2 0; linear_combination -h1
    · change Z 1 2 = Z 2 1; linear_combination h0
    · rfl
  -- Set `Y := Q⁻¹ * X * Pᵀ`; then `skewMat3 y * Y + Yᵀ * skewMat3 y = 0` for all `y` → `Y = 0`!
  let Y : Matrix (Fin 3) (Fin 3) ℂ := Q⁻¹ * X * Pᵀ
  have hY_eq : ∀ y : Qudit 3, skewMat3_r4 y * Y + Yᵀ * skewMat3_r4 y = 0 := fun y => by
    have hs := hsym_all y
    have hmul := congr_arg (fun M => P * M * Pᵀ) hs
    have hlhs : P * (P⁻¹ * skewMat3_r4 y * Q⁻¹ * X)ᵀ * Pᵀ = -(Yᵀ * skewMat3_r4 y) := by
      simp only [Matrix.transpose_mul, skewMat3_r4_transpose, Y, Matrix.transpose_transpose,
        Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      have hPinvT : (P⁻¹)ᵀ * Pᵀ = 1 := by rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hP, Matrix.transpose_one]
      rw [hPinvT, Matrix.mul_one]
    have hrhs : P * (P⁻¹ * skewMat3_r4 y * Q⁻¹ * X) * Pᵀ = skewMat3_r4 y * Y := by
      simp only [Y, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P P⁻¹, Matrix.mul_nonsing_inv _ hP, Matrix.one_mul]
    rw [hlhs, hrhs] at hmul
    rw [← hmul]; abel
  have hY0 : Y = 0 := by
    have e0 := hY_eq ![1, 0, 0]; have e1 := hY_eq ![0, 1, 0]; have e2 := hY_eq ![0, 0, 1]
    have c0_01 := congr_fun (congr_fun e0 0) 1
    have c0_02 := congr_fun (congr_fun e0 0) 2
    have c0_12 := congr_fun (congr_fun e0 1) 2
    have c1_01 := congr_fun (congr_fun e1 0) 1
    have c1_02 := congr_fun (congr_fun e1 0) 2
    have c1_12 := congr_fun (congr_fun e1 1) 2
    have c2_01 := congr_fun (congr_fun e2 0) 1
    have c2_02 := congr_fun (congr_fun e2 0) 2
    have c2_12 := congr_fun (congr_fun e2 1) 2
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
      Fin.sum_univ_three, skewMat3_r4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_zero, zero_mul, mul_zero,
      one_mul, mul_one, neg_mul, mul_neg, zero_add, add_zero]
      at c0_01 c0_02 c0_12 c1_01 c1_02 c1_12 c2_01 c2_02 c2_12
    ext i j; fin_cases i <;> fin_cases j
    · change Y 0 0 = 0; linear_combination (c0_12 + c1_02 - c2_01) / 2
    · change Y 0 1 = 0; exact c1_12
    · change Y 0 2 = 0; exact c2_12
    · change Y 1 0 = 0; linear_combination -c0_02
    · change Y 1 1 = 0; linear_combination (-c0_12 - c1_02 - c2_01) / 2
    · change Y 1 2 = 0; linear_combination -c2_02
    · change Y 2 0 = 0; exact c0_01
    · change Y 2 1 = 0; exact c1_01
    · change Y 2 2 = 0; linear_combination (-c0_12 + c1_02 + c2_01) / 2
  have hX0 : X = 0 := by
    have h1 := congr_arg (fun M => Q * M * (P⁻¹)ᵀ) hY0
    have hPt : Pᵀ * (P⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hP, Matrix.transpose_one]
    simp only [Y, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc, hPt, Matrix.mul_one] at h1
    rw [← Matrix.mul_assoc Q Q⁻¹, Matrix.mul_nonsing_inv _ hQ, Matrix.one_mul] at h1; exact h1
  exact hφ_c (by rw [hφ_tr c, hX0, Matrix.zero_mul, Matrix.trace_zero])

/-- **Complete Classification of `3`-dim Subspaces `V ≤ M₃(ℂ)` with `dim (so₃ · V) ≤ 5`**:
    Every subspace `V ≤ M₃(ℂ)` with `3 ≤ dim V`, no common left kernel, and `dim (so₃ · V) ≤ 5`
    MUST have a common right kernel (`∃ r ≠ 0, ∀ B ∈ V, B *ᵥ r = 0`)! -/
theorem so3_mul_subspace_dim_le_five_classify
    (V : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ))
    (hdimV : 3 ≤ Module.finrank ℂ V)
    (hno_left : ∀ u : Qudit 3, (∀ B ∈ V, Bᵀ *ᵥ u = 0) → u = 0)
    (hdim_so3V : Module.finrank ℂ
      (Submodule.span ℂ {M : Matrix (Fin 3) (Fin 3) ℂ | ∃ x : Qudit 3, ∃ B ∈ V, M = skewMat3_r4 x * B}) ≤ 5) :
    ∃ r : Qudit 3, r ≠ 0 ∧ ∀ B ∈ V, B *ᵥ r = 0 := by
  classical
  let S_prod := Submodule.span ℂ {M : Matrix (Fin 3) (Fin 3) ℂ | ∃ x : Qudit 3, ∃ B ∈ V, M = skewMat3_r4 x * B}
  -- Step 1: Every `B ∈ V` is singular (`B.det = 0`)!
  have hV_det : ∀ B ∈ V, B.det = 0 := by
    intro B₀ hB₀; by_contra hdet
    have hunit : IsUnit B₀.det := isUnit_iff_ne_zero.mpr hdet
    let mulR_inv : Matrix (Fin 3) (Fin 3) ℂ ≃ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
      { toFun := fun M => M * B₀⁻¹, invFun := fun M => M * B₀
        left_inv := fun M => by dsimp only; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]
        right_inv := fun M => by dsimp only; rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
        map_add' := fun _ _ => Matrix.add_mul _ _ _, map_smul' := fun _ _ => Matrix.smul_mul _ _ _ }
    let V' := V.map mulR_inv.toLinearMap
    let S' := S_prod.map mulR_inv.toLinearMap
    have hV'_dim : 3 ≤ Module.finrank ℂ V' := by rw [LinearEquiv.finrank_map_eq]; exact hdimV
    have hS'_dim : Module.finrank ℂ S' ≤ 5 := by rw [LinearEquiv.finrank_map_eq]; exact hdim_so3V
    let so3Sp : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) :=
      Submodule.span ℂ {A | ∃ x : Qudit 3, A = skewMat3_r4 x}
    have hso3_dim : Module.finrank ℂ so3Sp = 3 := by
      let f : Qudit 3 →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
        { toFun := skewMat3_r4, map_add' := skewMat3_r4_add, map_smul' := skewMat3_r4_smul }
      have hsp : so3Sp = LinearMap.range f := by
        apply le_antisymm
        · rw [Submodule.span_le]; rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩
        · rintro _ ⟨x, rfl⟩; exact Submodule.subset_span ⟨x, rfl⟩
      have hinj : Function.Injective f := by
        rw [injective_iff_map_eq_zero]; intro x hx; ext i; fin_cases i
        · have := congr_fun (congr_fun hx 2) 1; simpa [f, skewMat3_r4] using this
        · have := congr_fun (congr_fun hx 0) 2; simpa [f, skewMat3_r4] using this
        · have := congr_fun (congr_fun hx 1) 0; simpa [f, skewMat3_r4] using this
      rw [hsp, LinearMap.finrank_range_of_inj hinj]; simp [Qudit]
    have hso3_le : so3Sp ≤ S' := by
      rw [Submodule.span_le]; rintro _ ⟨x, rfl⟩
      refine ⟨skewMat3_r4 x * B₀, Submodule.subset_span ⟨x, B₀, hB₀, rfl⟩, ?_⟩
      change (skewMat3_r4 x * B₀) * B₀⁻¹ = skewMat3_r4 x
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
    -- Find complement of `so3Sp` inside `S'` (dim ≤ 2), so `S' ≤ so3Sp ⊔ span {M₁, M₂}`!
    let so3In : Submodule ℂ S' := so3Sp.comap S'.subtype
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl so3In
    have hdim_so3In : Module.finrank ℂ so3In = 3 := by
      have hmap : so3In.map S'.subtype = so3Sp := by
        ext M; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, so3In]
        exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨⟨M, hso3_le h⟩, h, rfl⟩⟩
      rw [← hmap, ← (Submodule.equivMapOfInjective S'.subtype Subtype.val_injective so3In).finrank_eq] at hso3_dim
      exact hso3_dim
    have hdimC : Module.finrank ℂ C ≤ 2 := by
      have hsum := Submodule.finrank_add_eq_of_isCompl hC; omega
    let C' : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) := C.map S'.subtype
    let eC : C ≃ₗ[ℂ] C' := Submodule.equivMapOfInjective S'.subtype Subtype.val_injective C
    let bC : Module.Basis (Fin (Module.finrank ℂ C')) ℂ C := (Module.finBasis ℂ C').map eC.symm
    have hdimC' : Module.finrank ℂ C' = Module.finrank ℂ C := eC.symm.finrank_eq
    let M₁ : Matrix (Fin 3) (Fin 3) ℂ := if h0 : 0 < Module.finrank ℂ C' then (bC ⟨0, h0⟩).val.val else 0
    let M₂ : Matrix (Fin 3) (Fin 3) ℂ := if h1 : 1 < Module.finrank ℂ C' then (bC ⟨1, h1⟩).val.val else 0
    have hS'_le : S' ≤ so3Sp ⊔ Submodule.span ℂ ({M₁, M₂} : Set _) := by
      intro M hM
      have hm : (⟨M, hM⟩ : S') ∈ so3In ⊔ C := by rw [hC.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hm with ⟨A, hA, B, hB, hAB⟩
      have hMeq : M = A.val + B.val := (congr_arg Subtype.val hAB).symm
      rw [hMeq]
      refine Submodule.add_mem _ (Submodule.mem_sup_left hA) (Submodule.mem_sup_right ?_)
      have hrep := (bC.sum_repr ⟨B, hB⟩).symm
      have hBeq : B.val = ∑ i : Fin (Module.finrank ℂ C'), bC.repr ⟨B, hB⟩ i • (bC i).val.val := by
        have h1 := congr_arg (fun z : C => z.val.val) hrep
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h1
      rw [hBeq]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      have hi : i.val = 0 ∨ i.val = 1 := by omega
      rcases hi with h0 | h1
      · have hpos : 0 < Module.finrank ℂ C' := by omega
        have heq : (bC i).val.val = M₁ := by simp [M₁, hpos, show i = ⟨0, hpos⟩ from Fin.ext h0]
        rw [heq]; exact Submodule.subset_span (Or.inl rfl)
      · have hpos : 1 < Module.finrank ℂ C' := by omega
        have heq : (bC i).val.val = M₂ := by simp [M₂, hpos, show i = ⟨1, hpos⟩ from Fin.ext h1]
        rw [heq]; exact Submodule.subset_span (Or.inr rfl)
    -- Every `X ∈ V'` satisfies `∀ x, skewMat3 x * X ∈ S' ≤ so3Sp ⊔ span {M₁, M₂}`, contradicting `dim ≤ 2`!
    let U : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) :=
      { carrier := {X | ∀ x : Qudit 3, skewMat3_r4 x * X ∈ so3Sp ⊔ Submodule.span ℂ ({M₁, M₂} : Set _)}
        add_mem' := fun {X₁ X₂} h1 h2 x => by rw [Matrix.mul_add]; exact Submodule.add_mem _ (h1 x) (h2 x)
        zero_mem' := fun x => by rw [Matrix.mul_zero]; exact Submodule.zero_mem _
        smul_mem' := fun α {X} hX x => by rw [Matrix.mul_smul]; exact Submodule.smul_mem _ α (hX x) }
    have hV'_le_U : V' ≤ U := by
      rintro _ ⟨B, hB, rfl⟩ x; apply hS'_le
      refine ⟨skewMat3_r4 x * B, Submodule.subset_span ⟨x, B, hB, rfl⟩, ?_⟩
      change (skewMat3_r4 x * B) * B₀⁻¹ = skewMat3_r4 x * (B * B₀⁻¹); rw [Matrix.mul_assoc]
    have hU_le2 : Module.finrank ℂ U ≤ 2 := so3_mul_mem_so3_sup_span2_dim_le_two M₁ M₂
    have hle := (Submodule.finrank_mono hV'_le_U).trans hU_le2
    omega
  -- Step 2: Suppose for contradiction `V` has NO common right kernel!
  by_contra hcr; push Not at hcr
  have hno_right : ∀ v : Qudit 3, (∀ B ∈ V, B *ᵥ v = 0) → v = 0 := fun v hv => by
    by_contra hv_ne; rcases hcr v hv_ne with ⟨B, hB, hne⟩; exact hne (hv B hB)
  -- Helper: any `(2, 1)`-compression space `V` with `3 ≤ dim V` and no common right kernel has `6 ≤ dim S_prod`!
  have hcomp_contrad : ∀ (U : Submodule ℂ (Qudit 3)), Module.finrank ℂ U = 2 →
      ∀ (w : Qudit 3), (∀ B ∈ V, ∀ u ∈ U, B *ᵥ u ∈ Submodule.span ℂ ({w} : Set _)) → False := by
    intro U hU_dim w hcomp
    let bU : Module.Basis (Fin 2) ℂ U := Module.finBasisOfFinrankEq ℂ U hU_dim
    let u0 : Qudit 3 := (bU 0).val
    let u1 : Qudit 3 := (bU 1).val
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hu0_ne : u0 ≠ 0 := fun h => one_ne_zero (Fintype.linearIndependent_iff.mp bU.linearIndependent ![1, 0] (by rw [Fin.sum_univ_two]; exact Subtype.ext (by simp [u0, h])) 0)
      exact hu0_ne (hno_right u0 fun B hB => by
        have hm := hcomp B hB u0 (bU 0).2; rw [hw0, Submodule.mem_span_singleton] at hm
        rcases hm with ⟨α, hα⟩; simpa using hα.symm)
    obtain ⟨Uc, hUc⟩ := Submodule.exists_isCompl U
    have hUc_dim : Module.finrank ℂ Uc = 1 := by
      have hsum := Submodule.finrank_add_eq_of_isCompl hUc
      have h3 : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
      rw [h3] at hsum; omega
    let bUc : Module.Basis (Fin 1) ℂ Uc := Module.finBasisOfFinrankEq ℂ Uc hUc_dim
    let u2 : Qudit 3 := (bUc 0).val
    have hget : ∀ (i : Fin 2) (B : V), ∃ α : ℂ, B.val *ᵥ (bU i).val = α • w := fun i B => by
      have hm := hcomp B.val B.2 (bU i).val (bU i).2; rw [Submodule.mem_span_singleton] at hm
      rcases hm with ⟨α, hα⟩; exact ⟨α, hα.symm⟩
    choose cf hcf using hget
    let evalAB : V →ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun B i => cf i B
        map_add' := fun B₁ B₂ => by
          ext i
          have hsum : (cf i (B₁ + B₂) - (cf i B₁ + cf i B₂)) • w = 0 := by
            rw [sub_smul, add_smul, ← hcf i (B₁ + B₂), ← hcf i B₁, ← hcf i B₂]
            change (B₁.val + B₂.val) *ᵥ (bU i).val - (B₁.val *ᵥ (bU i).val + B₂.val *ᵥ (bU i).val) = 0
            rw [Matrix.add_mulVec, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsum).resolve_right hw_ne)
        map_smul' := fun α B => by
          ext i
          have hsum : (cf i (α • B) - α * cf i B) • w = 0 := by
            rw [sub_smul, mul_smul, ← hcf i (α • B), ← hcf i B]
            change (α • B.val) *ᵥ (bU i).val - α • (B.val *ᵥ (bU i).val) = 0
            rw [Matrix.smul_mulVec, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsum).resolve_right hw_ne) }
    have hevalAB_surj : Function.Surjective evalAB := by
      rw [← LinearMap.range_eq_top]; by_contra hne
      have hlt : Module.finrank ℂ (LinearMap.range evalAB) < 2 := by
        have h1 := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne); rw [finrank_top] at h1; simpa using h1
      let rng := LinearMap.range evalAB
      let bR := Module.finBasis ℂ rng
      let ev : (Fin 2 → ℂ) →ₗ[ℂ] (Fin (Module.finrank ℂ rng) → ℂ) :=
        { toFun := fun g k => g ⬝ᵥ (bR k).val, map_add' := fun _ _ => by ext k; simp [add_dotProduct],
          map_smul' := fun _ _ => by ext k; simp [smul_dotProduct] }
      have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker ev) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker ev
        have hle : Module.finrank ℂ (LinearMap.range ev) ≤ Module.finrank ℂ rng := (Submodule.finrank_le _).trans (by simp)
        have h2 : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by simp
        change Module.finrank ℂ rng < 2 at hlt; omega
      have hker_ne : LinearMap.ker ev ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hker_pos; omega
      obtain ⟨g, hg_ker, hg_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have hgv0 : g 0 • u0 + g 1 • u1 = 0 := hno_right _ fun B hB => by
        let Bv : V := ⟨B, hB⟩
        have hdot : g ⬝ᵥ evalAB Bv = 0 := by
          have hrep := (bR.sum_repr ⟨evalAB Bv, ⟨Bv, rfl⟩⟩).symm
          have hcoe : evalAB Bv = ∑ k, bR.repr ⟨evalAB Bv, ⟨Bv, rfl⟩⟩ k • (bR k).val := by
            have h1 := congr_arg Subtype.val hrep; rw [Submodule.coe_sum] at h1; exact h1
          rw [hcoe, dotProduct_sum]
          exact Finset.sum_eq_zero fun k _ => by
            rw [dotProduct_smul, smul_eq_mul, show g ⬝ᵥ (bR k).val = 0 from congr_fun hg_ker k, mul_zero]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        change g 0 • (Bv.val *ᵥ (bU 0).val) + g 1 • (Bv.val *ᵥ (bU 1).val) = 0
        rw [hcf 0 Bv, hcf 1 Bv, smul_smul, smul_smul, ← add_smul]
        have heq : g 0 * cf 0 Bv + g 1 * cf 1 Bv = 0 := by simpa [dotProduct, Fin.sum_univ_two, evalAB] using hdot
        rw [heq, zero_smul]
      exact hg_ne (funext (Fintype.linearIndependent_iff.mp bU.linearIndependent g (by rw [Fin.sum_univ_two]; exact Subtype.ext hgv0)))
    obtain ⟨B1, hB1⟩ := hevalAB_surj ![1, 0]
    obtain ⟨B2, hB2⟩ := hevalAB_surj ![0, 1]
    have hkerAB_pos : 0 < Module.finrank ℂ (LinearMap.ker evalAB) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker evalAB
      rw [LinearMap.range_eq_top.mpr hevalAB_surj, finrank_top] at hrn
      have h2 : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by simp
      rw [h2] at hrn; omega
    have hkerAB_ne : LinearMap.ker evalAB ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hkerAB_pos; omega
    obtain ⟨B3, hB3_ker, hB3_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerAB_ne
    let v3 : Qudit 3 := B3.val *ᵥ u2
    have hv3_ne : v3 ≠ 0 := by
      intro hv3_0; apply hB3_ne; apply Subtype.ext; ext i j
      have hB3_all : ∀ x : Qudit 3, B3.val *ᵥ x = 0 := fun x => by
        have hx : x ∈ U ⊔ Uc := by rw [hUc.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hx with ⟨xU, hxU, xC, hxC, rfl⟩
        have hrU := (bU.sum_repr ⟨xU, hxU⟩).symm; rw [Fin.sum_univ_two] at hrU
        have hrC := (bUc.sum_repr ⟨xC, hxC⟩).symm; rw [Fin.sum_univ_one] at hrC
        have hxU_eq : xU = bU.repr ⟨xU, hxU⟩ 0 • (bU 0).val + bU.repr ⟨xU, hxU⟩ 1 • (bU 1).val := by simpa using congr_arg Subtype.val hrU
        have hxC_eq : xC = bUc.repr ⟨xC, hxC⟩ 0 • u2 := by simpa [u2] using congr_arg Subtype.val hrC
        have hc0 : cf 0 B3 = 0 := congr_fun hB3_ker 0
        have hc1 : cf 1 B3 = 0 := congr_fun hB3_ker 1
        rw [hxU_eq, hxC_eq, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
          Matrix.mulVec_smul, hcf 0 B3, hcf 1 B3, hc0, hc1, zero_smul, show B3.val *ᵥ u2 = 0 from hv3_0]; simp
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congr_fun (hB3_all (Pi.single j 1)) i
    let ev01 : S_prod →ₗ[ℂ] Qudit 3 × Qudit 3 :=
      { toFun := fun M => (M.val *ᵥ u0, M.val *ᵥ u1)
        map_add' := fun _ _ => by simp [Matrix.add_mulVec], map_smul' := fun _ _ => by simp [Matrix.smul_mulVec] }
    let Uw := Submodule.span ℂ {y : Qudit 3 | ∃ x : Qudit 3, y = skewMat3_r4 x *ᵥ w}
    have hUw_dim : Module.finrank ℂ Uw = 2 := finrank_so3_mulVec_r4 w hw_ne
    have hrng_ge4 : 4 ≤ Module.finrank ℂ (LinearMap.range ev01) := by
      let prodU : Submodule ℂ (Qudit 3 × Qudit 3) :=
        Uw.map (LinearMap.inl ℂ (Qudit 3) (Qudit 3)) ⊔ Uw.map (LinearMap.inr ℂ (Qudit 3) (Qudit 3))
      have hle : prodU ≤ LinearMap.range ev01 := by
        have hB1_0 : cf 0 B1 = 1 := congr_fun hB1 0; have hB1_1 : cf 1 B1 = 0 := congr_fun hB1 1
        have hB2_0 : cf 0 B2 = 0 := congr_fun hB2 0; have hB2_1 : cf 1 B2 = 1 := congr_fun hB2 1
        refine sup_le ?_ ?_
        · rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
          refine ⟨⟨skewMat3_r4 x * B1.val, Submodule.subset_span ⟨x, B1.val, B1.2, rfl⟩⟩, Prod.ext ?_ ?_⟩
          · change (skewMat3_r4 x * B1.val) *ᵥ (bU 0).val = skewMat3_r4 x *ᵥ w
            rw [← Matrix.mulVec_mulVec, hcf 0 B1, hB1_0, one_smul]
          · change (skewMat3_r4 x * B1.val) *ᵥ (bU 1).val = 0
            rw [← Matrix.mulVec_mulVec, hcf 1 B1, hB1_1, zero_smul, Matrix.mulVec_zero]
        · rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
          refine ⟨⟨skewMat3_r4 x * B2.val, Submodule.subset_span ⟨x, B2.val, B2.2, rfl⟩⟩, Prod.ext ?_ ?_⟩
          · change (skewMat3_r4 x * B2.val) *ᵥ (bU 0).val = 0
            rw [← Matrix.mulVec_mulVec, hcf 0 B2, hB2_0, zero_smul, Matrix.mulVec_zero]
          · change (skewMat3_r4 x * B2.val) *ᵥ (bU 1).val = skewMat3_r4 x *ᵥ w
            rw [← Matrix.mulVec_mulVec, hcf 1 B2, hB2_1, one_smul]
      have hdisj : Uw.map (LinearMap.inl ℂ (Qudit 3) (Qudit 3)) ⊓ Uw.map (LinearMap.inr ℂ (Qudit 3) (Qudit 3)) = ⊥ := by
        rw [eq_bot_iff]; rintro ⟨a, b⟩ ⟨⟨x, _, h1⟩, ⟨y, _, h2⟩⟩
        simp only [LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk.injEq] at h1 h2
        rw [Submodule.mem_bot]; exact Prod.ext h2.1.symm h1.2.symm
      have hdimP : Module.finrank ℂ prodU = 4 := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq
          (Uw.map (LinearMap.inl ℂ (Qudit 3) (Qudit 3))) (Uw.map (LinearMap.inr ℂ (Qudit 3) (Qudit 3)))
        have h1 := (Submodule.equivMapOfInjective (LinearMap.inl ℂ (Qudit 3) (Qudit 3)) (fun _ _ e => congr_arg Prod.fst e) Uw).finrank_eq
        have h2 := (Submodule.equivMapOfInjective (LinearMap.inr ℂ (Qudit 3) (Qudit 3)) (fun _ _ e => congr_arg Prod.snd e) Uw).finrank_eq
        rw [hdisj, finrank_bot, add_zero, ← h1, ← h2, hUw_dim] at hsum; exact hsum
      rw [← hdimP]; exact Submodule.finrank_mono hle
    have hker_ge2 : 2 ≤ Module.finrank ℂ (LinearMap.ker ev01) := by
      let ev2 : LinearMap.ker ev01 →ₗ[ℂ] Qudit 3 :=
        { toFun := fun M => M.val.val *ᵥ u2, map_add' := fun _ _ => Matrix.add_mulVec _ _ _,
          map_smul' := fun _ _ => Matrix.smul_mulVec _ _ _ }
      have hle : Submodule.span ℂ {y : Qudit 3 | ∃ x : Qudit 3, y = skewMat3_r4 x *ᵥ v3} ≤ LinearMap.range ev2 := by
        rw [Submodule.span_le]; rintro _ ⟨x, rfl⟩
        let M : S_prod := ⟨skewMat3_r4 x * B3.val, Submodule.subset_span ⟨x, B3.val, B3.2, rfl⟩⟩
        have hM_ker : M ∈ LinearMap.ker ev01 := by
          have hc0 : cf 0 B3 = 0 := congr_fun hB3_ker 0; have hc1 : cf 1 B3 = 0 := congr_fun hB3_ker 1
          rw [LinearMap.mem_ker]; apply Prod.ext
          · change (skewMat3_r4 x * B3.val) *ᵥ (bU 0).val = 0
            rw [← Matrix.mulVec_mulVec, hcf 0 B3, hc0, zero_smul, Matrix.mulVec_zero]
          · change (skewMat3_r4 x * B3.val) *ᵥ (bU 1).val = 0
            rw [← Matrix.mulVec_mulVec, hcf 1 B3, hc1, zero_smul, Matrix.mulVec_zero]
        exact ⟨⟨M, hM_ker⟩, by simp [ev2, M, v3, Matrix.mulVec_mulVec]⟩
      rw [← finrank_so3_mulVec_r4 v3 hv3_ne]
      exact (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le ev2)
    have hrn := LinearMap.finrank_range_add_finrank_ker ev01
    change Module.finrank ℂ S_prod ≤ 5 at hdim_so3V
    omega
  -- Step 3: Split on `dim V ≥ 4` vs `dim V = 3`!
  by_cases hV4 : 4 ≤ Module.finrank ℂ V
  · obtain ⟨V2, U2, hV2_dim, hU2_dim, hkill⟩ :=
      singular_mat3_dim_ge_four_compression V hV4 hV_det hno_right hno_left
    -- Find nonzero `w ⊥ V2` (dim 1); then `∀ B ∈ V, ∀ u ∈ U2, B *ᵥ u ∈ span {w}`!
    let bV2 : Module.Basis (Fin 2) ℂ V2 := Module.finBasisOfFinrankEq ℂ V2 hV2_dim
    let evV2 : Qudit 3 →ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun y i => (bV2 i).val ⬝ᵥ y
        map_add' := fun _ _ => by ext i; simp [dotProduct_add]
        map_smul' := fun _ _ => by ext i; simp [dotProduct_smul] }
    have hker_dim : Module.finrank ℂ (LinearMap.ker evV2) = 1 := by
      have hev_surj : Function.Surjective evV2 := by
        rw [← LinearMap.range_eq_top]; by_contra hne
        have hlt : Module.finrank ℂ (LinearMap.range evV2) < 2 := by
          have := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne); rw [finrank_top] at this; simpa using this
        obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range evV2)
        have hC_pos : 0 < Module.finrank ℂ C := by have hsum := Submodule.finrank_add_eq_of_isCompl hC; simp at hsum; omega
        have hC_ne : C ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hC_pos; omega
        obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
        let bC := Module.finBasis ℂ C
        have hex_i : ∃ i, bC.repr ⟨c, hc_mem⟩ i ≠ 0 := by
          by_contra hall; push Not at hall
          have h0 : bC.repr ⟨c, hc_mem⟩ = 0 := Finsupp.ext fun i => hall i
          exact hc_ne (congr_arg Subtype.val (bC.repr.injective (h0.trans (map_zero bC.repr).symm)))
        rcases hex_i with ⟨i, hi⟩
        let φ : (Fin 2 → ℂ) →ₗ[ℂ] ℂ := bC.coord i ∘ₗ LinearMap.snd ℂ _ C ∘ₗ (Submodule.prodEquivOfIsCompl _ C hC).symm.toLinearMap
        let g : Fin 2 → ℂ := fun j => φ (Pi.single j 1)
        have hg_ne : g ≠ 0 := by
          intro h0; apply hi
          have hc_exp : c = ∑ j : Fin 2, c j • Pi.single j (1 : ℂ) := by ext j'; simp [Finset.sum_apply, Pi.single_apply]
          have hφc : φ c = 0 := by
            conv_lhs => rw [hc_exp, map_sum]
            exact Finset.sum_eq_zero fun j _ => by rw [map_smul, show φ (Pi.single j 1) = 0 from congr_fun h0 j, smul_zero]
          have hpr : (Submodule.prodEquivOfIsCompl _ C hC).symm c = (0, ⟨c, hc_mem⟩) :=
            (Submodule.prodEquivOfIsCompl _ C hC).injective (by rw [LinearEquiv.apply_symm_apply]; simp)
          have hφc' : φ c = bC.repr ⟨c, hc_mem⟩ i := by
            change bC.coord i ((LinearMap.snd ℂ _ C) ((Submodule.prodEquivOfIsCompl _ C hC).symm c)) = _
            rw [hpr, LinearMap.snd_apply, Module.Basis.coord_apply]
          rw [hφc'] at hφc; exact hφc
        have hdep : g 0 • bV2 0 + g 1 • bV2 1 = 0 := by
          apply Subtype.ext; ext a
          have hφ0 : φ (evV2 (Pi.single a 1)) = 0 := by
            have hpr : (Submodule.prodEquivOfIsCompl _ C hC).symm (evV2 (Pi.single a 1)) =
                (⟨evV2 (Pi.single a 1), ⟨Pi.single a 1, rfl⟩⟩, 0) :=
              (Submodule.prodEquivOfIsCompl _ C hC).injective (by rw [LinearEquiv.apply_symm_apply]; simp)
            change bC.coord i ((LinearMap.snd ℂ _ C) ((Submodule.prodEquivOfIsCompl _ C hC).symm (evV2 (Pi.single a 1)))) = 0
            rw [hpr, LinearMap.snd_apply, map_zero]
          have hexp : evV2 (Pi.single a 1) = (bV2 0).val a • Pi.single 0 (1 : ℂ) + (bV2 1).val a • Pi.single 1 (1 : ℂ) := by
            ext j; fin_cases j <;> fin_cases a <;> simp [evV2, dotProduct, Fin.sum_univ_three]
          rw [hexp, map_add, map_smul, map_smul] at hφ0
          simpa [g, smul_eq_mul, mul_comm] using hφ0
        exact hg_ne (funext (Fintype.linearIndependent_iff.mp bV2.linearIndependent g (by rw [Fin.sum_univ_two]; exact hdep)))
      have hrn := LinearMap.finrank_range_add_finrank_ker evV2
      have h3 : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
      have h2 : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by simp
      rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top, h2, h3] at hrn; omega
    have hker_ne : LinearMap.ker evV2 ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hker_dim; omega
    obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hker_eq : Submodule.span ℂ ({w} : Set (Qudit 3)) = LinearMap.ker evV2 :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_ker))
        (by rw [finrank_span_singleton hw_ne, hker_dim])
    refine hcomp_contrad U2 hU2_dim w fun B hB u hu => ?_
    rw [hker_eq, LinearMap.mem_ker]; ext i; exact hkill B hB (bV2 i).val (bV2 i).2 u hu
  · -- `dim V = 3`: apply `singular_mat3_space_classification`!
    have hV3 : Module.finrank ℂ V = 3 := by omega
    let bV : Module.Basis (Fin 3) ℂ V := Module.finBasisOfFinrankEq ℂ V hV3
    let M3 : Qudit 3 →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
      { toFun := fun z => ∑ i : Fin 3, z i • (bV i).val
        map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ => by simp [Finset.smul_sum, smul_smul] }
    have hM3_mem : ∀ z : Qudit 3, M3 z ∈ V := fun z => by
      change (∑ i : Fin 3, z i • (bV i).val) ∈ V
      exact Submodule.sum_mem V fun i _ => V.smul_mem (z i) (bV i).2
    have hM3_surj : ∀ B ∈ V, ∃ z : Qudit 3, M3 z = B := fun B hB =>
      ⟨fun i => bV.repr ⟨B, hB⟩ i, by
        simpa only [M3, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum, Submodule.coe_smul_of_tower] using
          congr_arg Subtype.val (bV.sum_repr ⟨B, hB⟩)⟩
    have hM3_inj : Function.Injective M3 := by
      rw [injective_iff_map_eq_zero]; intro z hz
      exact funext (Fintype.linearIndependent_iff.mp bV.linearIndependent z (Subtype.ext hz))
    rcases singular_mat3_space_classification M3 (fun z => hV_det _ (hM3_mem z))
        (fun v hv => hno_right v fun B hB => by rcases hM3_surj B hB with ⟨z, rfl⟩; exact hv z)
        (fun u hu => hno_left u fun B hB => by rcases hM3_surj B hB with ⟨z, rfl⟩; exact hu z) with
        ⟨U, hU_dim, w, hcomp⟩ | ⟨P, Q, hP, hQ, hskew⟩
    · exact hcomp_contrad U hU_dim w fun B hB u hu => by rcases hM3_surj B hB with ⟨z, rfl⟩; exact hcomp z u hu
    · -- `V = P⁻¹ · so₃ · Q⁻¹`: `so3_mul_P_so3_eq_top` gives `S_prod = ⊤` (dim 9 > 5)!
      let φLin : Qudit 3 →ₗ[ℂ] Qudit 3 :=
        { toFun := fun z => ![(P * M3 z * Q) 2 1, (P * M3 z * Q) 0 2, (P * M3 z * Q) 1 0]
          map_add' := fun _ _ => by ext i; fin_cases i <;> simp [map_add, Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun _ _ => by ext i; fin_cases i <;> simp [map_smul] }
      have hφ_eq : ∀ z : Qudit 3, P * M3 z * Q = skewMat3_r4 (φLin z) := fun z => skewMat3_r4_of_skew _ (hskew z)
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
      have htop_le : (⊤ : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ)) ≤ S_prod := by
        rw [← so3_mul_P_so3_eq_top P Q hP hQ, Submodule.span_le]
        rintro _ ⟨x, y, rfl⟩
        refine Submodule.subset_span ⟨x, P⁻¹ * skewMat3_r4 y * Q⁻¹, ?_, rfl⟩
        have h1 : P * M3 (φ.symm y) * Q = skewMat3_r4 y := (hφ_eq _).trans (congr_arg skewMat3_r4 (φ.apply_symm_apply y))
        have heq : M3 (φ.symm y) = P⁻¹ * skewMat3_r4 y * Q⁻¹ := by
          calc M3 (φ.symm y) = (P⁻¹ * P) * M3 (φ.symm y) * (Q * Q⁻¹) := by
                rw [Matrix.nonsing_inv_mul _ hP, Matrix.mul_nonsing_inv _ hQ, Matrix.one_mul, Matrix.mul_one]
            _ = P⁻¹ * (P * M3 (φ.symm y) * Q) * Q⁻¹ := by simp only [Matrix.mul_assoc]
            _ = P⁻¹ * skewMat3_r4 y * Q⁻¹ := by rw [h1]
        rw [← heq]; exact hM3_mem _
      have h9 := (Submodule.finrank_mono htop_le).trans hdim_so3V
      have h9m : Module.finrank ℂ (Matrix (Fin 3) (Fin 3) ℂ) = 9 := by
        let eM : Matrix (Fin 3) (Fin 3) ℂ ≃ₗ[ℂ] (Fin 3 × Fin 3 → ℂ) :=
          { toFun := fun M p => M p.1 p.2, invFun := fun f i j => f (i, j),
            map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [eM.finrank_eq]; simp
      rw [finrank_top, h9m] at h9; omega

set_option maxHeartbeats 1600000 in
/-- **Rank-Free Branch-2 Closure at `(g_3 = 3, g_4 ≥ 4, dim sliceSpanL3 = 4)` (ALL qutrit ranks)**:
    Uses `bounded_rank2_mat43_compression` on `sliceSpanL3 h'`, closing `dim Rk0 ≥ 2` via `Rk0 ⊓ Y ≠ ⊥`
    and `dim W ≥ 2` via the 3-cycle `(v, y*, u)` from Theorem B2 (`period3_prodState_imp_ff`)! -/
theorem qutrit_g3_three_g4_ge_four_slice4_ff (h' : TwoQuditOp 3)
    (h3' : Module.finrank ℂ (GroundSpace1DOpenQ h' 3) = 3)
    (h4' : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h' 4))
    (hKL4 : Module.finrank ℂ (sliceSpanL3 h') = 4) :
    ∀ L : ℕ, IsFF1DOpenQ h' L := by
  classical
  let R' := rowSpaceQ h'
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
  let b3 : Module.Basis (Fin 3) ℂ (GroundSpace1DOpenQ h' 3) :=
    Module.finBasisOfFinrankEq ℂ (GroundSpace1DOpenQ h' 3) h3'
  let bSL : Module.Basis (Fin 4) ℂ (sliceSpanL3 h') :=
    Module.finBasisOfFinrankEq ℂ (sliceSpanL3 h') hKL4
  have hsnoc_memSL : ∀ (Φ : GroundSpace1DOpenQ h' 3) (z : Qudit 3),
      (fun p : Fin 3 × Fin 3 => ∑ c : Fin 3, z c * Φ.val ![p.1, p.2, c]) ∈ sliceSpanL3 h' := fun Φ z => by
    have heq : (fun p : Fin 3 × Fin 3 => ∑ c : Fin 3, z c * Φ.val ![p.1, p.2, c]) =
        ∑ c : Fin 3, z c • (fun p : Fin 3 × Fin 3 => Φ.val ![p.1, p.2, c]) := by
      ext ⟨a, b⟩; simp [Finset.sum_apply]
    rw [heq]; refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨Φ.val, Φ.2, c, rfl⟩
  let M : Qudit 3 →ₗ[ℂ] Matrix (Fin 4) (Fin 3) ℂ :=
    { toFun := fun z => Matrix.of fun i j =>
        bSL.repr ⟨fun p => ∑ c : Fin 3, z c * (b3 j).val ![p.1, p.2, c], hsnoc_memSL (b3 j) z⟩ i
      map_add' := fun z₁ z₂ => by
        ext i j; simp only [Matrix.of_apply, Matrix.add_apply]
        have heq : (⟨fun p => ∑ c : Fin 3, (z₁ + z₂) c * (b3 j).val ![p.1, p.2, c], hsnoc_memSL (b3 j) (z₁ + z₂)⟩ : sliceSpanL3 h') =
            ⟨fun p => ∑ c : Fin 3, z₁ c * (b3 j).val ![p.1, p.2, c], hsnoc_memSL (b3 j) z₁⟩ +
            ⟨fun p => ∑ c : Fin 3, z₂ c * (b3 j).val ![p.1, p.2, c], hsnoc_memSL (b3 j) z₂⟩ := by
          apply Subtype.ext; ext ⟨a, b⟩; simp [add_mul, Finset.sum_add_distrib]
        rw [heq, map_add, FunLike.coe_add, Pi.add_apply]
      map_smul' := fun α z => by
        ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        have heq : (⟨fun p => ∑ c : Fin 3, (α • z) c * (b3 j).val ![p.1, p.2, c], hsnoc_memSL (b3 j) (α • z)⟩ : sliceSpanL3 h') =
            α • ⟨fun p => ∑ c : Fin 3, z c * (b3 j).val ![p.1, p.2, c], hsnoc_memSL (b3 j) z⟩ := by
          apply Subtype.ext; ext ⟨a, b⟩; simp [Finset.mul_sum, mul_assoc]
        rw [heq, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] }
  have hM_mulVec : ∀ (z : Qudit 3) (v : Fin 3 → ℂ),
      bSL.repr.symm ((Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 4)).symm (M z *ᵥ v)) =
        ⟨fun p => ∑ c : Fin 3, z c * (∑ j : Fin 3, v j • b3 j : GroundSpace1DOpenQ h' 3).val ![p.1, p.2, c],
          hsnoc_memSL (∑ j : Fin 3, v j • b3 j) z⟩ := by
    intro z v; apply bSL.repr.injective; ext i
    rw [LinearEquiv.apply_symm_apply]
    change (M z *ᵥ v) i = bSL.repr _ i
    have hsum : (⟨fun p => ∑ c : Fin 3, z c * (∑ j : Fin 3, v j • b3 j : GroundSpace1DOpenQ h' 3).val ![p.1, p.2, c],
          hsnoc_memSL _ z⟩ : sliceSpanL3 h') =
        ∑ j : Fin 3, v j • ⟨fun p => ∑ c : Fin 3, z c * (b3 j).val ![p.1, p.2, c], hsnoc_memSL (b3 j) z⟩ := by
      apply Subtype.ext; ext ⟨a, b⟩
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => by ring
    rw [hsum, map_sum]
    have hfs : (∑ j : Fin 3, bSL.repr (v j • ⟨fun p => ∑ c : Fin 3, z c * (b3 j).val ![p.1, p.2, c],
          hsnoc_memSL (b3 j) z⟩)) i =
        ∑ j : Fin 3, (bSL.repr (v j • ⟨fun p => ∑ c : Fin 3, z c * (b3 j).val ![p.1, p.2, c],
          hsnoc_memSL (b3 j) z⟩)) i := by simp
    rw [hfs]
    simp only [Matrix.mulVec, dotProduct, M, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hM_rk : ∀ z : Qudit 3, Module.finrank ℂ (LinearMap.range (M z).mulVecLin) ≤ 2 := by
    intro z; by_contra hgt
    have h3 : Module.finrank ℂ (LinearMap.range (M z).mulVecLin) = 3 := by
      have hle := LinearMap.finrank_range_le (M z).mulVecLin; simp at hle; omega
    have hinj : Function.Injective (M z).mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
      have hrn := LinearMap.finrank_range_add_finrank_ker (M z).mulVecLin
      have h3f : Module.finrank ℂ (Fin 3 → ℂ) = 3 := by simp
      rw [h3, h3f] at hrn
      have hkb : LinearMap.ker (M z).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      rwa [hkb, Submodule.mem_bot] at hv
    apply hnot_surjR z
    rw [← LinearMap.range_eq_top]; by_contra hne_top
    have hlt : Module.finrank ℂ (LinearMap.range (algMulR R' 2 z)) < Module.finrank ℂ (QuadAlg R' 3) := by
      have := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne_top); rwa [finrank_top] at this
    let rng := LinearMap.range (algMulR R' 2 z)
    let bRng := Module.finBasis ℂ rng
    let evalR : GroundSpace1DOpenQ h' 3 →ₗ[ℂ] (Fin (Module.finrank ℂ rng) → ℂ) :=
      { toFun := fun Φ i => (Classical.choose (Submodule.mkQ_surjective (QuadIdeal R' 3) (bRng i).val)) ⬝ᵥ Φ.val
        map_add' := fun _ _ => by ext i; simp [dotProduct_add]
        map_smul' := fun _ _ => by ext i; simp [dotProduct_smul] }
    have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker evalR) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker evalR
      have hdimG3 := finrank_groundSpace1DOpenQ_eq_finrank_quadAlg h' 3
      have hle : Module.finrank ℂ (LinearMap.range evalR) ≤ Module.finrank ℂ rng := (Submodule.finrank_le _).trans (by simp)
      change Module.finrank ℂ rng < Module.finrank ℂ (QuadAlg R' 3) at hlt
      rw [← hdimG3] at hlt; omega
    have hker_ne : LinearMap.ker evalR ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hker_pos; omega
    obtain ⟨Φ, hΦ_ker, hΦ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    let v : Fin 3 → ℂ := fun j => b3.repr Φ j
    have hv_ne : v ≠ 0 := fun h0 => hΦ_ne (b3.repr.injective (by ext j; simpa [v] using congr_fun h0 j))
    have hMzv : M z *ᵥ v = 0 := by
      have h1 := hM_mulVec z v; rw [b3.sum_repr Φ] at h1
      have hzeroSL : (⟨fun p => ∑ c : Fin 3, z c * Φ.val ![p.1, p.2, c], hsnoc_memSL Φ z⟩ : sliceSpanL3 h') = 0 := by
        apply Subtype.ext; ext ⟨a, b⟩
        let e2 : QState 3 (Fin 2) := Pi.single ![a, b] 1
        let q3 : rng := ⟨algMulR R' 2 z ((QuadIdeal R' 2).mkQ e2), ⟨_, rfl⟩⟩
        have hrep := (bRng.sum_repr q3).symm
        have hdiff : mulRQ z e2 - ∑ i : Fin (Module.finrank ℂ rng),
            bRng.repr q3 i • Classical.choose (Submodule.mkQ_surjective (QuadIdeal R' 3) (bRng i).val) ∈ QuadIdeal R' 3 := by
          rw [← Submodule.Quotient.mk_eq_zero]
          change (QuadIdeal R' 3).mkQ (mulRQ z e2 - ∑ i : Fin (Module.finrank ℂ rng),
            bRng.repr q3 i • Classical.choose (Submodule.mkQ_surjective (QuadIdeal R' 3) (bRng i).val)) = 0
          rw [map_sub, map_sum]
          have hrhs : ∑ i : Fin (Module.finrank ℂ rng),
              (QuadIdeal R' 3).mkQ (bRng.repr q3 i • Classical.choose (Submodule.mkQ_surjective (QuadIdeal R' 3) (bRng i).val)) = q3.val := by
            have h1' : ∑ i : Fin (Module.finrank ℂ rng), bRng.repr q3 i • (bRng i).val = q3.val := by
              have := congr_arg Subtype.val hrep.symm; simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at this; exact this
            rw [← h1']; refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, Classical.choose_spec (Submodule.mkQ_surjective (QuadIdeal R' 3) (bRng i).val)]
          rw [hrhs]; exact sub_self _
        have hdot0 := dotProduct_eq_zero_of_mem_quadIdeal h' hdiff Φ.2
        rw [sub_dotProduct, sum_dotProduct] at hdot0
        have hsum0 : ∑ i : Fin (Module.finrank ℂ rng),
            (bRng.repr q3 i • Classical.choose (Submodule.mkQ_surjective (QuadIdeal R' 3) (bRng i).val)) ⬝ᵥ Φ.val = 0 :=
          Finset.sum_eq_zero fun i _ => by
            rw [smul_dotProduct, smul_eq_mul,
              show Classical.choose (Submodule.mkQ_surjective (QuadIdeal R' 3) (bRng i).val) ⬝ᵥ Φ.val = 0 from congr_fun hΦ_ker i,
              mul_zero]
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
      rw [hzeroSL] at h1
      have h2 := congr_arg bSL.repr h1; rw [LinearEquiv.apply_symm_apply, map_zero] at h2
      ext i; exact congr_fun (congr_arg (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 4)) h2) i
    exact hv_ne (hinj (by simpa using hMzv))
  have hM_no_right : ∀ v : Fin 3 → ℂ, (∀ z : Qudit 3, M z *ᵥ v = 0) → v = 0 := by
    intro v hv
    have hΦ0 : (∑ j : Fin 3, v j • b3 j : GroundSpace1DOpenQ h' 3) = 0 := by
      apply Subtype.ext; ext s
      have h1 := hM_mulVec (Pi.single (s 2) 1) v; rw [hv (Pi.single (s 2) 1), map_zero, map_zero] at h1
      have h2 := congr_fun (congr_arg Subtype.val h1.symm) (s 0, s 1)
      simp only [Submodule.coe_zero, Pi.zero_apply] at h2
      rw [Finset.sum_eq_single (s 2)] at h2
      · have hs : ![s 0, s 1, s 2] = s := by funext k; fin_cases k <;> rfl
        simpa [hs] using h2
      · intro c _ hc; simp [hc]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    exact funext (Fintype.linearIndependent_iff.mp b3.linearIndependent v hΦ0)
  have hM_full : (⨆ z : Qudit 3, LinearMap.range (M z).mulVecLin) = ⊤ := by
    let eSL : (Fin 4 → ℂ) ≃ₗ[ℂ] sliceSpanL3 h' :=
      (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 4)).symm.trans bSL.repr.symm
    let toSL : (Fin 4 → ℂ) →ₗ[ℂ] TwoQudit 3 := (sliceSpanL3 h').subtype.comp eSL.toLinearMap
    have htoSL_inj : Function.Injective toSL := Subtype.val_injective.comp eSL.injective
    have hKL_le : sliceSpanL3 h' ≤ (⨆ z : Qudit 3, LinearMap.range (M z).mulVecLin).map toSL := by
      rw [sliceSpanL3, Submodule.span_le]; rintro _ ⟨Φ, hΦ, c, rfl⟩
      refine ⟨M (Pi.single c 1) *ᵥ (fun j => b3.repr ⟨Φ, hΦ⟩ j),
        Submodule.mem_iSup_of_mem (Pi.single c 1) ⟨fun j => b3.repr ⟨Φ, hΦ⟩ j, rfl⟩, ?_⟩
      have h1 := hM_mulVec (Pi.single c 1) (fun j => b3.repr ⟨Φ, hΦ⟩ j)
      rw [b3.sum_repr ⟨Φ, hΦ⟩] at h1
      change (bSL.repr.symm ((Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 4)).symm
        (M (Pi.single c 1) *ᵥ fun j => b3.repr ⟨Φ, hΦ⟩ j))).val = _
      rw [h1]; ext ⟨a, b⟩; dsimp only
      rw [Finset.sum_eq_single c]; · simp
      · intro e _ he; simp [he]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [eq_top_iff]; intro w _
    rcases hKL_le (eSL w).2 with ⟨w', hw', hEq⟩
    rwa [htoSL_inj hEq] at hw'
  obtain ⟨U, hU_dim, k₀_vec, hk₀_vec_ne, hcomp⟩ :=
    bounded_rank2_mat43_compression M hM_rk hM_no_right hM_full
  let k₀ : TwoQudit 3 := (bSL.repr.symm ((Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 4)).symm k₀_vec)).val
  have hk₀_mem : k₀ ∈ opKerQ h' := sliceSpanL3_le_opKerQ h' (bSL.repr.symm _).2
  have hk₀_ne : k₀ ≠ 0 := fun h0 => hk₀_vec_ne (by
    have h1 : bSL.repr.symm ((Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 4)).symm k₀_vec) = 0 := Subtype.ext h0
    have h2 := congr_arg bSL.repr h1; rw [LinearEquiv.apply_symm_apply, map_zero] at h2
    ext i; exact congr_fun (congr_arg (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 4)) h2) i)
  let toG3 : (Fin 3 → ℂ) ≃ₗ[ℂ] GroundSpace1DOpenQ h' 3 :=
    (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 3)).symm.trans b3.repr.symm
  let U_G : Submodule ℂ (GroundSpace1DOpenQ h' 3) := U.map toG3.toLinearMap
  have hUG_dim : Module.finrank ℂ U_G = 2 := by rw [LinearEquiv.finrank_map_eq, hU_dim]
  have hUG_fac : ∀ Φ ∈ U_G, ∃ y : Qudit 3, ∀ s : Fin 3 → Fin 3, Φ.val s = k₀ (s 0, s 1) * y (s 2) := by
    rintro Φ ⟨u, hu, rfl⟩
    have hget : ∀ c : Fin 3, ∃ α : ℂ, (fun p : Fin 3 × Fin 3 => (toG3 u).val ![p.1, p.2, c]) = α • k₀ := fun c => by
      have hm := hcomp (Pi.single c 1) u hu; rw [Submodule.mem_span_singleton] at hm; rcases hm with ⟨α, hα⟩
      refine ⟨α, ?_⟩
      have h1 := hM_mulVec (Pi.single c 1) u
      have hto : (∑ j : Fin 3, u j • b3 j : GroundSpace1DOpenQ h' 3) = toG3 u := by
        apply b3.repr.injective; rw [show b3.repr (toG3 u) = (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 3)).symm u from
          b3.repr.apply_symm_apply _]
        apply (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 3)).injective
        rw [LinearEquiv.apply_symm_apply, map_sum, map_sum]; ext j
        simp [Finset.sum_apply, map_smul, Module.Basis.repr_self]
      rw [hto, ← hα, map_smul, map_smul] at h1
      have h2 := congr_arg Subtype.val h1.symm; ext ⟨a, b⟩
      have h3 := congr_fun h2 (a, b); simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul] at h3
      rw [Finset.sum_eq_single c] at h3; · simpa [k₀] using h3
      · intro e _ he; simp [he]
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
    choose y hy using hget; refine ⟨y, fun s => ?_⟩
    have h1 := congr_fun (hy (s 2)) (s 0, s 1)
    have hs : ![s 0, s 1, s 2] = s := by funext k; fin_cases k <;> rfl
    simp only [hs, Pi.smul_apply, smul_eq_mul] at h1; change (toG3 u).val s = k₀ (s 0, s 1) * y (s 2); rw [h1]; ring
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
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Submodule.coe_zero, Pi.zero_apply, hy₀ s, hy₁ s]; linear_combination k₀ (s 0, s 1) * hc
    have hdepU : g 0 • bU 0 + g 1 • bU 1 = 0 := Subtype.ext (toG3.injective (by simpa [Φ₀, Φ₁] using hdepG))
    exact Fintype.linearIndependent_iff.mp bU.linearIndependent g (by rw [Fin.sum_univ_two]; exact hdepU)
  let Y : Submodule ℂ (Qudit 3) := Submodule.span ℂ (Set.range ![y₀, y₁])
  have hY_dim : Module.finrank ℂ Y = 2 := by rw [finrank_span_eq_card hy_li, Fintype.card_fin]
  let Rk0 : Submodule ℂ (Qudit 3) := Submodule.span ℂ (Set.range fun a : Fin 3 => (fun b : Fin 3 => k₀ (a, b)))
  have hRk0_Y : ∀ r ∈ Rk0, ∀ y ∈ Y, tensorVecQ r y ∈ opKerQ h' := by
    have hgen : ∀ (a : Fin 3) (i : Fin 2), tensorVecQ (fun b => k₀ (a, b)) (![y₀, y₁] i) ∈ opKerQ h' := fun a i => by
      have hsat := (applyTwoSiteQ_eq_zero_iff h' (by decide : (1 : Fin 3) ≠ ⟨2, by decide⟩) (![Φ₀, Φ₁] i).val).mp
        ((![Φ₀, Φ₁] i).2 1 (by decide)) ![a, a, a]
      convert hsat using 1; ext ⟨b, c⟩; simp only [sliceQ, tensorVecQ]
      have hset : setTwoQ ![a, a, a] 1 ⟨2, by decide⟩ b c = ![a, b, c] := by funext k; fin_cases k <;> simp [setTwoQ]
      rw [hset]; fin_cases i; exact (hy₀ ![a, b, c]).symm; exact (hy₁ ![a, b, c]).symm
    intro r hr y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
    · rintro _ ⟨a, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨i, rfl⟩; exact hgen a i
      · convert (opKerQ h').zero_mem using 1; ext ⟨b, c⟩; simp [tensorVecQ]
      · intro u v _ _ hu hv
        have heq : tensorVecQ (fun b => k₀ (a, b)) (u + v) = tensorVecQ (fun b => k₀ (a, b)) u + tensorVecQ (fun b => k₀ (a, b)) v := by
          ext ⟨b, c⟩; simp [tensorVecQ, mul_add]
        rw [heq]; exact (opKerQ h').add_mem hu hv
      · intro α u _ hu
        have heq : tensorVecQ (fun b => k₀ (a, b)) (α • u) = α • tensorVecQ (fun b => k₀ (a, b)) u := by
          ext ⟨b, c⟩; simp [tensorVecQ]; ring
        rw [heq]; exact (opKerQ h').smul_mem α hu
    · convert (opKerQ h').zero_mem using 1; ext ⟨b, c⟩; simp [tensorVecQ]
    · intro u v _ _ hu hv
      have heq : tensorVecQ (u + v) y = tensorVecQ u y + tensorVecQ v y := by ext ⟨b, c⟩; simp [tensorVecQ, add_mul]
      rw [heq]; exact (opKerQ h').add_mem hu hv
    · intro α u _ hu
      have heq : tensorVecQ (α • u) y = α • tensorVecQ u y := by ext ⟨b, c⟩; simp [tensorVecQ]; ring
      rw [heq]; exact (opKerQ h').smul_mem α hu
  have hRk0_pos : 0 < Module.finrank ℂ Rk0 := by
    have hex : ∃ a b : Fin 3, k₀ (a, b) ≠ 0 := by by_contra hall; push Not at hall; exact hk₀_ne (by ext ⟨a, b⟩; exact hall a b)
    rcases hex with ⟨a, b, hab⟩; rw [Module.finrank_pos_iff]
    exact ⟨⟨⟨fun c => k₀ (a, c), Submodule.subset_span ⟨a, rfl⟩⟩, 0, fun e => hab (congr_fun (congr_arg Subtype.val e) b)⟩⟩
  by_cases hRk0_ge2 : 2 ≤ Module.finrank ℂ Rk0
  · -- `dim Rk0 ≥ 2` and `dim Y = 2` inside `ℂ³` → `Rk0 ⊓ Y ≠ ⊥` → `w ⊗ w ∈ opKerQ h'`!
    have hinf_pos : 0 < Module.finrank ℂ ↥(Rk0 ⊓ Y) := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq Rk0 Y
      have hle3 : Module.finrank ℂ ↥(Rk0 ⊔ Y) ≤ 3 := (Submodule.finrank_le _).trans (by simp [Qudit])
      omega
    have hinf_ne : Rk0 ⊓ Y ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hinf_pos; omega
    obtain ⟨w, ⟨hwR, hwY⟩, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
    exact (prodStateQ_ff_all_geometries h' ⟨w, hw_ne, hRk0_Y w hwR w hwY⟩).1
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
    have hvY_le : ∀ y ∈ Y, tensorVecQ v y ∈ opKerQ h' := fun y hy => hRk0_Y v hv_mem y hy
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
        · -- `W := {x | x ⊗ u ∈ opKerQ h'}`: if `2 ≤ dim W`, `W ⊓ Y ≠ ⊥` gives a 3-cycle `(v, y*, u)`!
          let W : Submodule ℂ (Qudit 3) :=
            { carrier := {x | tensorVecQ x u ∈ opKerQ h'}
              add_mem' := fun {x₁ x₂} h1 h2 => by
                have heq : tensorVecQ (x₁ + x₂) u = tensorVecQ x₁ u + tensorVecQ x₂ u := by ext ⟨a, b⟩; simp [tensorVecQ, add_mul]
                change tensorVecQ (x₁ + x₂) u ∈ opKerQ h'; rw [heq]; exact (opKerQ h').add_mem h1 h2
              zero_mem' := by
                change tensorVecQ 0 u ∈ opKerQ h'
                have hz : tensorVecQ (0 : Qudit 3) u = 0 := by ext ⟨a, b⟩; simp [tensorVecQ]
                rw [hz]; exact (opKerQ h').zero_mem
              smul_mem' := fun α {x} hx => by
                have heq : tensorVecQ (α • x) u = α • tensorVecQ x u := by ext ⟨a, b⟩; simp [tensorVecQ]; ring
                change tensorVecQ (α • x) u ∈ opKerQ h'; rw [heq]; exact (opKerQ h').smul_mem α hx }
          by_cases hW_ge2 : 2 ≤ Module.finrank ℂ W
          · have hinf_pos : 0 < Module.finrank ℂ ↥(W ⊓ Y) := by
              have hsum := Submodule.finrank_sup_add_finrank_inf_eq W Y
              have hle3 : Module.finrank ℂ ↥(W ⊔ Y) ≤ 3 := (Submodule.finrank_le _).trans (by simp [Qudit])
              omega
            have hinf_ne : W ⊓ Y ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hinf_pos; omega
            obtain ⟨ystar, ⟨hyW, hyY⟩, hys_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
            exact period3_of_segre_self_proj hv_ne hys_ne hu_ne (hvY_le ystar hyY) hyW
              (by convert hk₀_mem using 1; ext ⟨a, b⟩; exact (hk0_uv a b).symm)
          · -- `dim W ≤ 1`: exact rank-free contradiction with `dim sliceSpanL3 h' = 4`!
            exfalso
            have hW_le1 : Module.finrank ℂ W ≤ 1 := by omega
            obtain ⟨Uc, hUc⟩ := Submodule.exists_isCompl U
            have hdim_c : Module.finrank ℂ Uc = 1 := by
              have hsum := Submodule.finrank_add_eq_of_isCompl hUc; simp at hsum; omega
            let bUc : Module.Basis (Fin 1) ℂ Uc := Module.finBasisOfFinrankEq ℂ Uc hdim_c
            let Φ₂ : GroundSpace1DOpenQ h' 3 := toG3 (bUc 0).val
            have hbG3_li : LinearIndependent ℂ ![Φ₀, Φ₁, Φ₂] := by
              rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_three] at hg
              have hdepV : g 0 • (bU 0).val + g 1 • (bU 1).val + g 2 • (bUc 0).val = 0 :=
                toG3.injective (by simpa [Φ₀, Φ₁, Φ₂] using hg)
              have hmemU : g 0 • (bU 0).val + g 1 • (bU 1).val ∈ U := U.add_mem (U.smul_mem _ (bU 0).2) (U.smul_mem _ (bU 1).2)
              have hzeroC : g 2 • (bUc 0).val = 0 := by
                have hin : g 2 • (bUc 0).val ∈ U ⊓ Uc := ⟨(eq_neg_of_add_eq_zero_right hdepV) ▸ U.neg_mem hmemU, Uc.smul_mem _ (bUc 0).2⟩
                rwa [hUc.inf_eq_bot, Submodule.mem_bot] at hin
              have hg2 : g 2 = 0 := Fintype.linearIndependent_iff.mp bUc.linearIndependent (fun _ => g 2) (by rw [Fin.sum_univ_one]; exact Subtype.ext hzeroC) 0
              rw [hg2, zero_smul, add_zero] at hdepV
              have hg01 := Fintype.linearIndependent_iff.mp bU.linearIndependent ![g 0, g 1] (by rw [Fin.sum_univ_two]; exact Subtype.ext hdepV)
              intro i; fin_cases i; exact hg01 0; exact hg01 1; exact hg2
            let bG3 : Module.Basis (Fin 3) ℂ (GroundSpace1DOpenQ h' 3) :=
              basisOfLinearIndependentOfCardEqFinrank hbG3_li (by simp [h3'])
            obtain ⟨Y', hY'⟩ := Submodule.exists_isCompl Y
            have hdimY' : Module.finrank ℂ Y' = 1 := by
              have hsum := Submodule.finrank_add_eq_of_isCompl hY'
              have h3q : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
              rw [h3q] at hsum; omega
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
              have h1 := hf_dot (bY' 0).val; rw [h0] at h1; simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h1
              have hpr : (Submodule.prodEquivOfIsCompl Y Y' hY').symm (bY' 0).val = (0, bY' 0) :=
                (Submodule.prodEquivOfIsCompl Y Y' hY').injective (by rw [LinearEquiv.apply_symm_apply]; simp)
              have h2 : φY (bY' 0).val = 1 := by
                change bY'.coord 0 ((LinearMap.snd ℂ Y Y') ((Submodule.prodEquivOfIsCompl Y Y' hY').symm (bY' 0).val)) = 1
                rw [hpr, LinearMap.snd_apply]; simp
              rw [h2] at h1; exact zero_ne_one h1
            let w : TwoQudit 3 := fun p => ∑ c : Fin 3, f_vec c * Φ₂.val ![p.1, p.2, c]
            have hw_ne : w ≠ 0 := by
              intro hw0
              have hex_c : ∃ c₀ : Fin 3, f_vec c₀ ≠ 0 := by by_contra hall; push Not at hall; exact hf_ne (funext hall)
              rcases hex_c with ⟨c₀, hc₀⟩
              let F3 : Finset (TwoQudit 3) :=
                {k₀} ∪ (Finset.univ.erase c₀).image (fun c : Fin 3 => (fun p : Fin 3 × Fin 3 => Φ₂.val ![p.1, p.2, c]))
              let S3 : Submodule ℂ (TwoQudit 3) := Submodule.span ℂ (F3 : Set (TwoQudit 3))
              have hΦ2_c0 : (fun p : Fin 3 × Fin 3 => Φ₂.val ![p.1, p.2, c₀]) ∈ S3 := by
                have heq : (fun p : Fin 3 × Fin 3 => Φ₂.val ![p.1, p.2, c₀]) =
                    ∑ c ∈ Finset.univ.erase c₀, (-(f_vec c₀)⁻¹ * f_vec c) • (fun p => Φ₂.val ![p.1, p.2, c]) := by
                  ext ⟨a, b⟩; have h1 := congr_fun hw0 (a, b); simp only [w, Pi.zero_apply] at h1
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)] at h1
                  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                  have h2 := congr_arg ((f_vec c₀)⁻¹ * ·) (eq_neg_of_add_eq_zero_left h1)
                  rw [← mul_assoc, inv_mul_cancel₀ hc₀, one_mul, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib] at h2
                  rw [h2]; refine Finset.sum_congr rfl fun c _ => by ring
                rw [heq]; refine Submodule.sum_mem _ fun c hc => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
                simp only [F3, Finset.coe_union, Finset.coe_singleton, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe]
                exact Or.inr ⟨c, hc, rfl⟩
              have hle_S3 : sliceSpanL3 h' ≤ S3 := by
                rw [sliceSpanL3, Submodule.span_le]; rintro _ ⟨Φ, hΦ, c, rfl⟩
                have hrep := (bG3.sum_repr ⟨Φ, hΦ⟩).symm; rw [Fin.sum_univ_three] at hrep
                have hslice : (fun p : Fin 3 × Fin 3 => Φ ![p.1, p.2, c]) =
                    (bG3.repr ⟨Φ, hΦ⟩ 0 * y₀ c + bG3.repr ⟨Φ, hΦ⟩ 1 * y₁ c) • k₀ +
                    (bG3.repr ⟨Φ, hΦ⟩ 2) • (fun p => Φ₂.val ![p.1, p.2, c]) := by
                  ext ⟨a, b⟩; have h1 := congr_fun (congr_arg Subtype.val hrep) ![a, b, c]
                  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
                    smul_eq_mul, bG3, coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.cons_val_zero,
                    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
                    hy₀ ![a, b, c], hy₁ ![a, b, c]] at h1 ⊢; linear_combination h1
                rw [hslice]; refine S3.add_mem (S3.smul_mem _ (Submodule.subset_span (by simp [F3]))) (S3.smul_mem _ ?_)
                by_cases hcc : c = c₀
                · subst hcc; exact hΦ2_c0
                · refine Submodule.subset_span ?_
                  simp only [F3, Finset.coe_union, Finset.coe_singleton, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe]
                  exact Or.inr ⟨c, Finset.mem_erase.mpr ⟨hcc, Finset.mem_univ c⟩, rfl⟩
              have hcard : F3.card ≤ 3 := by
                calc F3.card ≤ ({k₀} : Finset _).card + ((Finset.univ.erase c₀).image _).card := Finset.card_union_le _ _
                  _ ≤ 1 + (Finset.univ.erase c₀).card := Nat.add_le_add_left Finset.card_image_le 1
                  _ = 3 := by rw [Finset.card_erase_of_mem (Finset.mem_univ c₀)]; decide
              have hle1 : Module.finrank ℂ (sliceSpanL3 h') ≤ Module.finrank ℂ S3 := Submodule.finrank_mono hle_S3
              have hle2 : Module.finrank ℂ S3 ≤ (F3 : Set (TwoQudit 3)).toFinset.card := finrank_span_le_card (F3 : Set (TwoQudit 3))
              have hset : (F3 : Set (TwoQudit 3)).toFinset = F3 := by ext x; simp only [Set.mem_toFinset, Finset.mem_coe]
              have hle3 : (F3 : Set (TwoQudit 3)).toFinset.card = F3.card := congr_arg Finset.card hset
              omega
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
            have hker_le2 : Module.finrank ℂ (LinearMap.ker extractX2) ≤ 2 := by
              have hv_ex : ∃ b₀ : Fin 3, v b₀ ≠ 0 := by by_contra hall; push Not at hall; exact hv_ne (funext hall)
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
                have hexp : (![y₀, y₁] j) = ∑ c : Fin 3, (![y₀, y₁] j) c • Pi.single c (1 : ℂ) := by ext c'; simp [Finset.sum_apply, Pi.single_apply]
                have hlin : ∑ c : Fin 3, dY i c * (![y₀, y₁] j) c = bY.coord i (projY (![y₀, y₁] j)) := by
                  conv_rhs => rw [hexp, map_sum, map_sum]
                  simp only [dY, map_smul, smul_eq_mul, mul_comm]
                rw [hlin]
                have hpy : projY (![y₀, y₁] j) = bY j := Subtype.ext (by
                  rw [hproj_id _ (Submodule.subset_span ⟨j, rfl⟩)]
                  change ![y₀, y₁] j = ((Module.Basis.span hy_li) j : Qudit 3); rw [Module.Basis.span_apply])
                rw [hpy, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
              have hx_memW : ∀ (Ψ : LinearMap.ker extractX2) (i : Fin 2),
                  (fun a => bG3.repr ⟨fun t => Ψ.val.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ.val.2 a⟩ ⟨i.val, by omega⟩) ∈ W := by
                intro Ψ i
                show tensorVecQ _ u ∈ opKerQ h'
                have hsum_mem : (fun p : Fin 3 × Fin 3 => ∑ c : Fin 3, dY i c * Ψ.val.val ![p.1, p.2, b₀, c]) ∈ opKerQ h' := by
                  have heq : (fun p : Fin 3 × Fin 3 => ∑ c : Fin 3, dY i c * Ψ.val.val ![p.1, p.2, b₀, c]) =
                      ∑ c : Fin 3, dY i c • sliceQ Ψ.val.val 0 ⟨1, by decide⟩ ![b₀, b₀, b₀, c] := by
                    ext ⟨a, b⟩; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sliceQ]
                    refine Finset.sum_congr rfl fun c _ => ?_
                    have hset : setTwoQ ![b₀, b₀, b₀, c] 0 ⟨1, by decide⟩ a b = ![a, b, b₀, c] := by funext k; fin_cases k <;> simp [setTwoQ]
                    rw [hset]
                  rw [heq]; refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_
                  exact (applyTwoSiteQ_eq_zero_iff h' (by decide : (0 : Fin 4) ≠ ⟨1, by decide⟩) Ψ.val.val).mp
                    (Ψ.val.2 0 (by decide)) ![b₀, b₀, b₀, c]
                have hval : (fun p : Fin 3 × Fin 3 => ∑ c : Fin 3, dY i c * Ψ.val.val ![p.1, p.2, b₀, c]) =
                    (v b₀) • tensorVecQ (fun a => bG3.repr ⟨fun t => Ψ.val.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ.val.2 a⟩ ⟨i.val, by omega⟩) u := by
                  ext ⟨a, b⟩
                  have hrep := (bG3.sum_repr ⟨fun t => Ψ.val.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ.val.2 a⟩).symm
                  rw [Fin.sum_univ_three] at hrep
                  have hx20 : bG3.repr ⟨fun t => Ψ.val.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ.val.2 a⟩ 2 = 0 := congr_fun Ψ.2 a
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
                  rw [hsplit, hdotY i 0, hdotY i 1]; fin_cases i <;> simp [tensorVecQ] <;> ring
                rw [hval] at hsum_mem
                have hinv := (opKerQ h').smul_mem (v b₀)⁻¹ hsum_mem
                rwa [smul_smul, inv_mul_cancel₀ hb₀, one_smul] at hinv
              let embW : LinearMap.ker extractX2 →ₗ[ℂ] W × W :=
                { toFun := fun Ψ => (⟨_, hx_memW Ψ 0⟩, ⟨_, hx_memW Ψ 1⟩)
                  map_add' := fun Ψ₁ Ψ₂ => by
                    apply Prod.ext <;> apply Subtype.ext <;> ext a
                    · have heq : (⟨fun t => (Ψ₁ + Ψ₂).val.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ (Ψ₁ + Ψ₂).val.2 a⟩ : GroundSpace1DOpenQ h' 3) =
                          ⟨fun t => Ψ₁.val.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ₁.val.2 a⟩ +
                          ⟨fun t => Ψ₂.val.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ₂.val.2 a⟩ := by apply Subtype.ext; rfl
                      change bG3.repr _ 0 = bG3.repr _ 0 + bG3.repr _ 0; rw [heq, map_add]; rfl
                    · have heq : (⟨fun t => (Ψ₁ + Ψ₂).val.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ (Ψ₁ + Ψ₂).val.2 a⟩ : GroundSpace1DOpenQ h' 3) =
                          ⟨fun t => Ψ₁.val.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ₁.val.2 a⟩ +
                          ⟨fun t => Ψ₂.val.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ₂.val.2 a⟩ := by apply Subtype.ext; rfl
                      change bG3.repr _ 1 = bG3.repr _ 1 + bG3.repr _ 1; rw [heq, map_add]; rfl
                  map_smul' := fun α Ψ => by
                    apply Prod.ext <;> apply Subtype.ext <;> ext a
                    · have heq : (⟨fun t => (α • Ψ).val.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ (α • Ψ).val.2 a⟩ : GroundSpace1DOpenQ h' 3) =
                          α • ⟨fun t => Ψ.val.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ.val.2 a⟩ := by apply Subtype.ext; rfl
                      change bG3.repr _ 0 = α * bG3.repr _ 0; rw [heq, map_smul]; rfl
                    · have heq : (⟨fun t => (α • Ψ).val.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ (α • Ψ).val.2 a⟩ : GroundSpace1DOpenQ h' 3) =
                          α • ⟨fun t => Ψ.val.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ.val.2 a⟩ := by apply Subtype.ext; rfl
                      change bG3.repr _ 1 = α * bG3.repr _ 1; rw [heq, map_smul]; rfl }
              have hembW_inj : Function.Injective embW := by
                rw [injective_iff_map_eq_zero]; intro Ψ h0; apply Subtype.ext; apply Subtype.ext; ext s
                have hrep := (bG3.sum_repr ⟨fun t => Ψ.val.val (Fin.cons (s 0) t), cons_mem_groundSpace1DOpenQ Ψ.val.2 (s 0)⟩).symm
                rw [Fin.sum_univ_three] at hrep
                have hx0 : bG3.repr ⟨fun t => Ψ.val.val (Fin.cons (s 0) t), _⟩ 0 = 0 := congr_fun (congr_arg (fun z : W × W => z.1.val) h0) (s 0)
                have hx1 : bG3.repr ⟨fun t => Ψ.val.val (Fin.cons (s 0) t), _⟩ 1 = 0 := congr_fun (congr_arg (fun z : W × W => z.2.val) h0) (s 0)
                have hx2 : bG3.repr ⟨fun t => Ψ.val.val (Fin.cons (s 0) t), _⟩ 2 = 0 := congr_fun Ψ.2 (s 0)
                have h1 := congr_fun (congr_arg Subtype.val hrep) (Fin.tail s)
                simp only [Fin.cons_self_tail, hx0, hx1, hx2, zero_smul, add_zero, Submodule.coe_zero, Pi.zero_apply] at h1; exact h1
              have hle := LinearMap.finrank_le_finrank_of_injective hembW_inj; rw [Module.finrank_prod] at hle; omega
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
                      have hcons : Fin.cons (α := fun _ => Fin 3) (s 0) ![s 1, s 2, c] = Fin.snoc s c := by funext k; fin_cases k <;> rfl
                      have hx2 : bG3.repr ⟨fun t => Ψ.val (Fin.cons (s 0) t), _⟩ 2 = x.val (s 0) := congr_fun hΨ_eq (s 0)
                      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
                        smul_eq_mul, hcons, hx2, bG3, coe_basisOfLinearIndependentOfCardEqFinrank,
                        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
                        Matrix.tail_cons, hy₀ ![s 1, s 2, c], hy₁ ![s 1, s 2, c]] at h1; exact h1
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
              have hex_w : ∃ p : Fin 3 × Fin 3, w p ≠ 0 := by by_contra hall; push Not at hall; exact hw_ne (funext hall)
              rcases hex_w with ⟨⟨b, c⟩, hbc⟩
              apply Subtype.ext; ext a; exact (mul_eq_zero.mp (congr_fun (congr_arg Subtype.val hx) ![a, b, c])).resolve_right hbc
            let S2_G : Submodule ℂ (GroundSpace1DOpenQ h' 3) := LinearMap.range tenW
            have hS2G_ge2 : 2 ≤ Module.finrank ℂ S2_G := by rw [LinearMap.finrank_range_of_inj htenW_inj]; exact hrange_ge2
            have hinf_pos : 0 < Module.finrank ℂ ↥(S2_G ⊓ U_G) := by
              have hsum := Submodule.finrank_sup_add_finrank_inf_eq S2_G U_G
              have hle3 : Module.finrank ℂ ↥(S2_G ⊔ U_G) ≤ 3 := (Submodule.finrank_le _).trans h3'.le
              omega
            have hinf_ne : S2_G ⊓ U_G ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hinf_pos; omega
            obtain ⟨Θ, ⟨⟨x₀, hx₀_eq⟩, hΘ_UG⟩, hΘ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
            obtain ⟨y, hy⟩ := hUG_fac Θ hΘ_UG
            have hx₀_ne : x₀.val ≠ 0 := fun h0 => hΘ_ne (by rw [← hx₀_eq]; apply Subtype.ext; ext s; simp [tenW, h0])
            have hex_a₀ : ∃ a₀ : Fin 3, x₀.val a₀ ≠ 0 := by by_contra hall; push Not at hall; exact hx₀_ne (funext hall)
            rcases hex_a₀ with ⟨a₀, ha₀⟩
            have hw_eq : ∀ b c : Fin 3, w (b, c) = ((x₀.val a₀)⁻¹ * u a₀) * (v b * y c) := fun b c => by
              have h1 := congr_fun (congr_arg Subtype.val hx₀_eq) ![a₀, b, c]
              rw [hy ![a₀, b, c]] at h1; change x₀.val a₀ * w (b, c) = k₀ (a₀, b) * y c at h1
              rw [hk0_uv a₀ b] at h1; field_simp [ha₀]; linear_combination h1
            have hnot_le : ¬ (S2_G ≤ U_G) := by
              intro hle
              have hsub : LinearMap.range extractX2 ≤ Submodule.span ℂ ({u} : Set (Qudit 3)) := by
                intro x hx; obtain ⟨yx, hyx⟩ := hUG_fac (tenW ⟨x, hx⟩) (hle ⟨⟨x, hx⟩, rfl⟩)
                have hex_w : ∃ b c : Fin 3, w (b, c) ≠ 0 := by by_contra hall; push Not at hall; exact hw_ne (by ext ⟨b, c⟩; exact hall b c)
                rcases hex_w with ⟨b, c, hbc⟩; rw [Submodule.mem_span_singleton]
                refine ⟨(w (b, c))⁻¹ * (v b * yx c), ?_⟩; ext a
                have h1 := hyx ![a, b, c]; change x a * w (b, c) = k₀ (a, b) * yx c at h1
                rw [hk0_uv a b] at h1; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hbc]; linear_combination h1.symm
              have hle1 := (Submodule.finrank_mono hsub).trans (finrank_span_singleton hu_ne).le; omega
            have hsup_top : S2_G ⊔ U_G = ⊤ := by
              apply Submodule.eq_of_le_of_finrank_le le_top
              have hlt : Module.finrank ℂ U_G < Module.finrank ℂ ↥(S2_G ⊔ U_G) :=
                Submodule.finrank_lt_finrank_of_lt
                  (lt_of_le_of_ne (le_sup_right : U_G ≤ S2_G ⊔ U_G) fun heq => by
                    apply hnot_le; rw [heq]; exact le_sup_left)
              rw [finrank_top, h3']; omega
            have hKL_le3 : sliceSpanL3 h' ≤ tensorSubspace ⊤ (Submodule.span ℂ ({v} : Set (Qudit 3))) := by
              rw [sliceSpanL3, Submodule.span_le]; rintro _ ⟨Φ, hΦ, c, rfl⟩
              have hmem : (⟨Φ, hΦ⟩ : GroundSpace1DOpenQ h' 3) ∈ S2_G ⊔ U_G := by rw [hsup_top]; trivial
              rcases Submodule.mem_sup.mp hmem with ⟨Θ1, ⟨x, rfl⟩, Θ2, hΘ2, hsum⟩
              obtain ⟨y2, hy2⟩ := hUG_fac Θ2 hΘ2
              change (fun p : Fin 3 × Fin 3 => Φ ![p.1, p.2, c]) ∈ tensorSubspace ⊤ (Submodule.span ℂ ({v} : Set (Qudit 3)))
              rw [mem_tensorSubspace_iff_slices]; refine ⟨fun _ => trivial, fun a => ?_⟩
              rw [Submodule.mem_span_singleton]
              refine ⟨x.val a * ((x₀.val a₀)⁻¹ * u a₀) * y c + u a * y2 c, ?_⟩; ext b
              have h1 := congr_fun (congr_arg Subtype.val hsum) ![a, b, c]
              simp only [Submodule.coe_add, Pi.add_apply, tenW, LinearMap.coe_mk, AddHom.coe_mk,
                hy2 ![a, b, c], Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.head_cons, Matrix.tail_cons, hw_eq b c, hk0_uv a b, Pi.smul_apply, smul_eq_mul] at h1 ⊢
              linear_combination h1
            have hdim_tv : Module.finrank ℂ (tensorSubspace (⊤ : Submodule ℂ (Qudit 3)) (Submodule.span ℂ ({v} : Set (Qudit 3)))) ≤ 3 := by
              let embV : Qudit 3 →ₗ[ℂ] TwoQudit 3 :=
                { toFun := fun x p => x p.1 * v p.2
                  map_add' := fun _ _ => by ext ⟨a, b⟩; simp [add_mul]
                  map_smul' := fun _ _ => by ext ⟨a, b⟩; simp [mul_assoc] }
              have hle : tensorSubspace ⊤ (Submodule.span ℂ ({v} : Set (Qudit 3))) ≤ LinearMap.range embV := by
                intro N hN; rw [mem_tensorSubspace_iff_slices] at hN
                choose g hg using fun a => Submodule.mem_span_singleton.mp (hN.2 a)
                refine ⟨g, ?_⟩; ext ⟨a, b⟩; simpa [embV, Pi.smul_apply, smul_eq_mul] using congr_fun (hg a) b
              exact (Submodule.finrank_mono hle).trans ((LinearMap.finrank_range_le embV).trans (by simp [Qudit]))
            have h4le3 := (Submodule.finrank_mono hKL_le3).trans hdim_tv
            omega

/-- **Branch 2 (`dim K = 5, g_3 = 3, g_4 ≥ 4`) Complete Closure**:
    Splits on `dim sliceSpanL3 h ∈ {≤ 3, 4, 5}`:
    - `≤ 3`: `sliceSpanL3_dim_le_three_ff` (cutoff `6`),
    - `= 4`: `qutrit_g3_three_g4_ge_four_slice4_ff`,
    - `= 5`: ruled out by `bounded_rank2_mat53_impossible`! -/
theorem qutrit_dimK_five_g3_three_g4_ge_four_ff (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 5)
    (hdim3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 3)
    (hdim4 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 4))
    (h6 : IsFF1DOpenQ h 6) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  classical
  have hSL_le5 : Module.finrank ℂ (sliceSpanL3 h) ≤ 5 :=
    (Submodule.finrank_mono (sliceSpanL3_le_opKerQ h)).trans hdimK.le
  by_cases hSL3 : Module.finrank ℂ (sliceSpanL3 h) ≤ 3
  · exact sliceSpanL3_dim_le_three_ff h hSL3 h6
  · by_cases hSL4 : Module.finrank ℂ (sliceSpanL3 h) = 4
    · exact qutrit_g3_three_g4_ge_four_slice4_ff h hdim3 hdim4 hSL4
    · -- `dim sliceSpanL3 h = 5` is IMPOSSIBLE by `bounded_rank2_mat53_impossible`!
      exfalso
      have hSL5 : Module.finrank ℂ (sliceSpanL3 h) = 5 := by omega
      let R := rowSpaceQ h
      have hnot_surjR : ∀ z : Qudit 3, ¬ Function.Surjective (algMulR R 2 z) := by
        intro z hsurj2
        have hsurj3 := algMulR_surjective_succ (by decide : 1 ≤ 2) R z hsurj2
        have hrn := LinearMap.finrank_range_add_finrank_ker (algMulR R 3 z)
        rw [LinearMap.range_eq_top.mpr hsurj3, finrank_top] at hrn
        have hA3 : Module.finrank ℂ (QuadAlg R 3) = 3 := by rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]; exact hdim3
        have hA4 : 4 ≤ Module.finrank ℂ (QuadAlg R 4) := by rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]; exact hdim4
        change Module.finrank ℂ (QuadAlg R 4) + _ = Module.finrank ℂ (QuadAlg R 3) at hrn; omega
      let b3 : Module.Basis (Fin 3) ℂ (GroundSpace1DOpenQ h 3) := Module.finBasisOfFinrankEq ℂ _ hdim3
      let bSL : Module.Basis (Fin 5) ℂ (sliceSpanL3 h) := Module.finBasisOfFinrankEq ℂ _ hSL5
      have hsnoc_memSL : ∀ (Φ : GroundSpace1DOpenQ h 3) (z : Qudit 3),
          (fun p : Fin 3 × Fin 3 => ∑ c : Fin 3, z c * Φ.val ![p.1, p.2, c]) ∈ sliceSpanL3 h := fun Φ z => by
        have heq : (fun p : Fin 3 × Fin 3 => ∑ c : Fin 3, z c * Φ.val ![p.1, p.2, c]) =
            ∑ c : Fin 3, z c • (fun p => Φ.val ![p.1, p.2, c]) := by ext ⟨a, b⟩; simp [Finset.sum_apply]
        rw [heq]; exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Φ.val, Φ.2, c, rfl⟩)
      let M : Qudit 3 →ₗ[ℂ] Matrix (Fin 5) (Fin 3) ℂ :=
        { toFun := fun z => Matrix.of fun i j =>
            bSL.repr ⟨fun p => ∑ c : Fin 3, z c * (b3 j).val ![p.1, p.2, c], hsnoc_memSL (b3 j) z⟩ i
          map_add' := fun z₁ z₂ => by
            ext i j; simp only [Matrix.of_apply, Matrix.add_apply]
            have heq : (⟨fun p => ∑ c : Fin 3, (z₁ + z₂) c * (b3 j).val ![p.1, p.2, c], hsnoc_memSL (b3 j) (z₁ + z₂)⟩ : sliceSpanL3 h) =
                ⟨fun p => ∑ c : Fin 3, z₁ c * (b3 j).val ![p.1, p.2, c], hsnoc_memSL (b3 j) z₁⟩ +
                ⟨fun p => ∑ c : Fin 3, z₂ c * (b3 j).val ![p.1, p.2, c], hsnoc_memSL (b3 j) z₂⟩ := by
              apply Subtype.ext; ext ⟨a, b⟩; simp [add_mul, Finset.sum_add_distrib]
            rw [heq, map_add, FunLike.coe_add, Pi.add_apply]
          map_smul' := fun α z => by
            ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
            have heq : (⟨fun p => ∑ c : Fin 3, (α • z) c * (b3 j).val ![p.1, p.2, c], hsnoc_memSL (b3 j) (α • z)⟩ : sliceSpanL3 h) =
                α • ⟨fun p => ∑ c : Fin 3, z c * (b3 j).val ![p.1, p.2, c], hsnoc_memSL (b3 j) z⟩ := by
              apply Subtype.ext; ext ⟨a, b⟩; simp [Finset.mul_sum, mul_assoc]
            rw [heq, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] }
      have hM_mulVec : ∀ (z : Qudit 3) (v : Fin 3 → ℂ),
          bSL.repr.symm ((Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 5)).symm (M z *ᵥ v)) =
            ⟨fun p => ∑ c : Fin 3, z c * (∑ j : Fin 3, v j • b3 j : GroundSpace1DOpenQ h 3).val ![p.1, p.2, c],
              hsnoc_memSL (∑ j : Fin 3, v j • b3 j) z⟩ := by
        intro z v; apply bSL.repr.injective; ext i; rw [LinearEquiv.apply_symm_apply]; change (M z *ᵥ v) i = bSL.repr _ i
        have hsum : (⟨fun p => ∑ c : Fin 3, z c * (∑ j : Fin 3, v j • b3 j : GroundSpace1DOpenQ h 3).val ![p.1, p.2, c],
              hsnoc_memSL _ z⟩ : sliceSpanL3 h) =
            ∑ j : Fin 3, v j • ⟨fun p => ∑ c : Fin 3, z c * (b3 j).val ![p.1, p.2, c], hsnoc_memSL (b3 j) z⟩ := by
          apply Subtype.ext; ext ⟨a, b⟩
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => by ring
        rw [hsum, map_sum]
        have hfs : (∑ j : Fin 3, bSL.repr (v j • ⟨fun p => ∑ c : Fin 3, z c * (b3 j).val ![p.1, p.2, c], hsnoc_memSL (b3 j) z⟩)) i =
            ∑ j : Fin 3, (bSL.repr (v j • ⟨fun p => ∑ c : Fin 3, z c * (b3 j).val ![p.1, p.2, c], hsnoc_memSL (b3 j) z⟩)) i := by simp
        rw [hfs]; simp only [Matrix.mulVec, dotProduct, M, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
          map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hM_rk : ∀ z : Qudit 3, Module.finrank ℂ (LinearMap.range (M z).mulVecLin) ≤ 2 := by
        intro z; by_contra hgt
        have h3 : Module.finrank ℂ (LinearMap.range (M z).mulVecLin) = 3 := by
          have hle := LinearMap.finrank_range_le (M z).mulVecLin; simp at hle; omega
        have hinj : Function.Injective (M z).mulVecLin := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
          have hrn := LinearMap.finrank_range_add_finrank_ker (M z).mulVecLin
          have h3f : Module.finrank ℂ (Fin 3 → ℂ) = 3 := by simp
          rw [h3, h3f] at hrn
          have hkb : LinearMap.ker (M z).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
          rwa [hkb, Submodule.mem_bot] at hv
        apply hnot_surjR z; rw [← LinearMap.range_eq_top]; by_contra hne_top
        have hlt : Module.finrank ℂ (LinearMap.range (algMulR R 2 z)) < Module.finrank ℂ (QuadAlg R 3) := by
          have := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne_top); rwa [finrank_top] at this
        let rng := LinearMap.range (algMulR R 2 z); let bRng := Module.finBasis ℂ rng
        let evalR : GroundSpace1DOpenQ h 3 →ₗ[ℂ] (Fin (Module.finrank ℂ rng) → ℂ) :=
          { toFun := fun Φ i => (Classical.choose (Submodule.mkQ_surjective (QuadIdeal R 3) (bRng i).val)) ⬝ᵥ Φ.val
            map_add' := fun _ _ => by ext i; simp [dotProduct_add]
            map_smul' := fun _ _ => by ext i; simp [dotProduct_smul] }
        have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker evalR) := by
          have hrn := LinearMap.finrank_range_add_finrank_ker evalR
          have hdimG3 := finrank_groundSpace1DOpenQ_eq_finrank_quadAlg h 3
          have hle : Module.finrank ℂ (LinearMap.range evalR) ≤ Module.finrank ℂ rng := (Submodule.finrank_le _).trans (by simp)
          change Module.finrank ℂ rng < Module.finrank ℂ (QuadAlg R 3) at hlt; rw [← hdimG3] at hlt; omega
        have hker_ne : LinearMap.ker evalR ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hker_pos; omega
        obtain ⟨Φ, hΦ_ker, hΦ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
        let v : Fin 3 → ℂ := fun j => b3.repr Φ j
        have hv_ne : v ≠ 0 := fun h0 => hΦ_ne (b3.repr.injective (by ext j; simpa [v] using congr_fun h0 j))
        have hMzv : M z *ᵥ v = 0 := by
          have h1 := hM_mulVec z v; rw [b3.sum_repr Φ] at h1
          have hzeroSL : (⟨fun p => ∑ c : Fin 3, z c * Φ.val ![p.1, p.2, c], hsnoc_memSL Φ z⟩ : sliceSpanL3 h) = 0 := by
            apply Subtype.ext; ext ⟨a, b⟩
            let e2 : QState 3 (Fin 2) := Pi.single ![a, b] 1
            let q3 : rng := ⟨algMulR R 2 z ((QuadIdeal R 2).mkQ e2), ⟨_, rfl⟩⟩
            have hrep := (bRng.sum_repr q3).symm
            have hdiff : mulRQ z e2 - ∑ i : Fin (Module.finrank ℂ rng),
                bRng.repr q3 i • Classical.choose (Submodule.mkQ_surjective (QuadIdeal R 3) (bRng i).val) ∈ QuadIdeal R 3 := by
              rw [← Submodule.Quotient.mk_eq_zero]
              change (QuadIdeal R 3).mkQ (mulRQ z e2 - ∑ i : Fin (Module.finrank ℂ rng),
                bRng.repr q3 i • Classical.choose (Submodule.mkQ_surjective (QuadIdeal R 3) (bRng i).val)) = 0
              rw [map_sub, map_sum]
              have hrhs : ∑ i : Fin (Module.finrank ℂ rng),
                  (QuadIdeal R 3).mkQ (bRng.repr q3 i • Classical.choose (Submodule.mkQ_surjective (QuadIdeal R 3) (bRng i).val)) = q3.val := by
                have h1' : ∑ i : Fin (Module.finrank ℂ rng), bRng.repr q3 i • (bRng i).val = q3.val := by
                  have := congr_arg Subtype.val hrep.symm; simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at this; exact this
                rw [← h1']; refine Finset.sum_congr rfl fun i _ => ?_
                rw [map_smul, Classical.choose_spec (Submodule.mkQ_surjective (QuadIdeal R 3) (bRng i).val)]
              rw [hrhs]; exact sub_self _
            have hdot0 := dotProduct_eq_zero_of_mem_quadIdeal h hdiff Φ.2
            rw [sub_dotProduct, sum_dotProduct] at hdot0
            have hsum0 : ∑ i : Fin (Module.finrank ℂ rng),
                (bRng.repr q3 i • Classical.choose (Submodule.mkQ_surjective (QuadIdeal R 3) (bRng i).val)) ⬝ᵥ Φ.val = 0 :=
              Finset.sum_eq_zero fun i _ => by
                rw [smul_dotProduct, smul_eq_mul,
                  show Classical.choose (Submodule.mkQ_surjective (QuadIdeal R 3) (bRng i).val) ⬝ᵥ Φ.val = 0 from congr_fun hΦ_ker i,
                  mul_zero]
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
          rw [hzeroSL] at h1
          have h2 := congr_arg bSL.repr h1; rw [LinearEquiv.apply_symm_apply, map_zero] at h2
          ext i; exact congr_fun (congr_arg (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 5)) h2) i
        exact hv_ne (hinj (by simpa using hMzv))
      have hM_no_right : ∀ v : Fin 3 → ℂ, (∀ z : Qudit 3, M z *ᵥ v = 0) → v = 0 := by
        intro v hv
        have hΦ0 : (∑ j : Fin 3, v j • b3 j : GroundSpace1DOpenQ h 3) = 0 := by
          apply Subtype.ext; ext s
          have h1 := hM_mulVec (Pi.single (s 2) 1) v; rw [hv (Pi.single (s 2) 1), map_zero, map_zero] at h1
          have h2 := congr_fun (congr_arg Subtype.val h1.symm) (s 0, s 1)
          simp only [Submodule.coe_zero, Pi.zero_apply] at h2
          rw [Finset.sum_eq_single (s 2)] at h2
          · have hs : ![s 0, s 1, s 2] = s := by funext k; fin_cases k <;> rfl
            simpa [hs] using h2
          · intro c _ hc; simp [hc]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        exact funext (Fintype.linearIndependent_iff.mp b3.linearIndependent v hΦ0)
      have hM_full : (⨆ z : Qudit 3, LinearMap.range (M z).mulVecLin) = ⊤ := by
        let eSL : (Fin 5 → ℂ) ≃ₗ[ℂ] sliceSpanL3 h := (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 5)).symm.trans bSL.repr.symm
        let toSL : (Fin 5 → ℂ) →ₗ[ℂ] TwoQudit 3 := (sliceSpanL3 h).subtype.comp eSL.toLinearMap
        have htoSL_inj : Function.Injective toSL := Subtype.val_injective.comp eSL.injective
        have hKL_le : sliceSpanL3 h ≤ (⨆ z : Qudit 3, LinearMap.range (M z).mulVecLin).map toSL := by
          rw [sliceSpanL3, Submodule.span_le]; rintro _ ⟨Φ, hΦ, c, rfl⟩
          refine ⟨M (Pi.single c 1) *ᵥ (fun j => b3.repr ⟨Φ, hΦ⟩ j),
            Submodule.mem_iSup_of_mem (Pi.single c 1) ⟨fun j => b3.repr ⟨Φ, hΦ⟩ j, rfl⟩, ?_⟩
          have h1 := hM_mulVec (Pi.single c 1) (fun j => b3.repr ⟨Φ, hΦ⟩ j); rw [b3.sum_repr ⟨Φ, hΦ⟩] at h1
          change (bSL.repr.symm ((Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 5)).symm
            (M (Pi.single c 1) *ᵥ fun j => b3.repr ⟨Φ, hΦ⟩ j))).val = _
          rw [h1]; ext ⟨a, b⟩; dsimp only; rw [Finset.sum_eq_single c]; · simp
          · intro e _ he; simp [he]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [eq_top_iff]; intro w _; rcases hKL_le (eSL w).2 with ⟨w', hw', hEq⟩; rwa [htoSL_inj hEq] at hw'
      exact bounded_rank2_mat53_impossible M hM_rk hM_no_right hM_full

set_option maxHeartbeats 1200000 in
/-- **Rank-Free Compression-Space Elimination at `(g_3 = 3, g_4 = 3)` (ALL qutrit ranks `r = 0..9`)**:
    For EVERY `h : TwoQuditOp 3` with `dim G_3(h) = 3`, `dim G_4(h) = 3`, and a `(2, 1)`-compression
    on `algMulL 3`, `∀ L, IsFF1DOpenQ h L` unconditionally! -/
theorem qutrit_g3_three_comp_ff (h : TwoQuditOp 3)
    (hdim3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 3)
    (hdim4 : Module.finrank ℂ (GroundSpace1DOpenQ h 4) = 3)
    (U : Submodule ℂ (QuadAlg (rowSpaceQ h) 3)) (hdimU : Module.finrank ℂ U = 2)
    (w : QuadAlg (rowSpaceQ h) 4)
    (hcomp : ∀ z : Qudit 3, ∀ u ∈ U, algMulL (rowSpaceQ h) 3 z u ∈ Submodule.span ℂ ({w} : Set _)) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  classical
  let R := rowSpaceQ h
  obtain ⟨w_rep, hw_rep⟩ := Submodule.mkQ_surjective (QuadIdeal R 4) w
  let evalW : GroundSpace1DOpenQ h 4 →ₗ[ℂ] ℂ :=
    { toFun := fun Ψ => w_rep ⬝ᵥ Ψ.val, map_add' := fun _ _ => by simp [dotProduct_add],
      map_smul' := fun _ _ => by simp [dotProduct_smul] }
  let H : Submodule ℂ (GroundSpace1DOpenQ h 4) := LinearMap.ker evalW
  have hdimH : 2 ≤ Module.finrank ℂ H := by
    have hrn := LinearMap.finrank_range_add_finrank_ker evalW
    have hle1 : Module.finrank ℂ (LinearMap.range evalW) ≤ 1 := (Submodule.finrank_le _).trans (by simp)
    change 2 ≤ Module.finrank ℂ (LinearMap.ker evalW); omega
  let bU : Module.Basis (Fin 2) ℂ U := Module.finBasisOfFinrankEq ℂ U hdimU
  let uRep (i : Fin 2) : QState 3 (Fin 3) := Classical.choose (Submodule.mkQ_surjective (QuadIdeal R 3) (bU i).val)
  have huRep : ∀ i : Fin 2, (QuadIdeal R 3).mkQ (uRep i) = (bU i).val := fun i =>
    Classical.choose_spec (Submodule.mkQ_surjective (QuadIdeal R 3) (bU i).val)
  let evalU : GroundSpace1DOpenQ h 3 →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun Φ i => uRep i ⬝ᵥ Φ.val, map_add' := fun _ _ => by ext i; simp [dotProduct_add],
      map_smul' := fun _ _ => by ext i; simp [dotProduct_smul] }
  have hevalU_surj : Function.Surjective evalU := by
    rw [← LinearMap.range_eq_top]; by_contra hne
    have hlt : Module.finrank ℂ (LinearMap.range evalU) < 2 := by
      have h1 := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne); rw [finrank_top] at h1; simpa using h1
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range evalU)
    have hdimC_pos : 0 < Module.finrank ℂ C := by have hsum := Submodule.finrank_add_eq_of_isCompl hC; simp at hsum; omega
    have hC_ne : C ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hdimC_pos; omega
    obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
    let projC : (Fin 2 → ℂ) →ₗ[ℂ] C := LinearMap.snd ℂ _ C ∘ₗ (Submodule.prodEquivOfIsCompl _ C hC).symm.toLinearMap
    let bC := Module.finBasis ℂ C
    have hex_j : ∃ j, bC.repr ⟨c, hc_mem⟩ j ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : bC.repr ⟨c, hc_mem⟩ = 0 := Finsupp.ext fun j => hall j
      exact hc_ne (congr_arg Subtype.val (bC.repr.injective (h0.trans (map_zero bC.repr).symm)))
    rcases hex_j with ⟨j, hj⟩
    let φ : (Fin 2 → ℂ) →ₗ[ℂ] ℂ := bC.coord j ∘ₗ projC
    let g : Fin 2 → ℂ := fun i => φ (Pi.single i 1)
    have hg_ne : g ≠ 0 := by
      intro h0; apply hj
      have hc_eq : c = ∑ i : Fin 2, c i • Pi.single i (1 : ℂ) := by ext i'; simp [Finset.sum_apply, Pi.single_apply]
      have hφc : φ c = 0 := by
        conv_lhs => rw [hc_eq, map_sum]
        exact Finset.sum_eq_zero fun i _ => by rw [map_smul, show φ (Pi.single i 1) = 0 from congr_fun h0 i, smul_zero]
      have hpr : (Submodule.prodEquivOfIsCompl _ C hC).symm c = (0, ⟨c, hc_mem⟩) :=
        (Submodule.prodEquivOfIsCompl _ C hC).injective (by rw [LinearEquiv.apply_symm_apply]; simp)
      have hφc' : φ c = bC.repr ⟨c, hc_mem⟩ j := by
        change bC.coord j ((LinearMap.snd ℂ _ C) ((Submodule.prodEquivOfIsCompl _ C hC).symm c)) = _
        rw [hpr, LinearMap.snd_apply, Module.Basis.coord_apply]
      rw [hφc'] at hφc; exact hφc
    have hmem_ideal : g 0 • uRep 0 + g 1 • uRep 1 ∈ QuadIdeal R 3 := by
      by_contra hnm; obtain ⟨Φ, hΦ, hdot⟩ := exists_groundState_dot_ne_zero h hnm; apply hdot
      have hφ0 : φ (evalU ⟨Φ, hΦ⟩) = 0 := by
        have hpr : (Submodule.prodEquivOfIsCompl _ C hC).symm (evalU ⟨Φ, hΦ⟩) = (⟨evalU ⟨Φ, hΦ⟩, ⟨⟨Φ, hΦ⟩, rfl⟩⟩, 0) :=
          (Submodule.prodEquivOfIsCompl _ C hC).injective (by rw [LinearEquiv.apply_symm_apply]; simp)
        change bC.coord j ((LinearMap.snd ℂ _ C) ((Submodule.prodEquivOfIsCompl _ C hC).symm (evalU ⟨Φ, hΦ⟩))) = 0
        rw [hpr, LinearMap.snd_apply, map_zero]
      have hexp : evalU ⟨Φ, hΦ⟩ = (uRep 0 ⬝ᵥ Φ) • Pi.single 0 (1 : ℂ) + (uRep 1 ⬝ᵥ Φ) • Pi.single 1 (1 : ℂ) := by
        ext i; fin_cases i <;> simp [evalU]
      rw [hexp, map_add, map_smul, map_smul] at hφ0
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at hφ0 ⊢; linear_combination hφ0
    have hdep : g 0 • bU 0 + g 1 • bU 1 = 0 := Subtype.ext (by
      have h0 : (QuadIdeal R 3).mkQ (g 0 • uRep 0 + g 1 • uRep 1) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hmem_ideal
      rw [map_add, map_smul, map_smul, huRep 0, huRep 1] at h0; exact h0)
    exact hg_ne (funext (Fintype.linearIndependent_iff.mp bU.linearIndependent g (by rw [Fin.sum_univ_two]; exact hdep)))
  have hdim_kerU : Module.finrank ℂ (LinearMap.ker evalU) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker evalU
    rw [LinearMap.range_eq_top.mpr hevalU_surj, finrank_top, hdim3] at hrn; simp at hrn; omega
  have hkerU_ne : LinearMap.ker evalU ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hdim_kerU; omega
  obtain ⟨Φ₀, hΦ₀_ker, hΦ₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerU_ne
  have hkerU_eq : Submodule.span ℂ ({Φ₀} : Set (GroundSpace1DOpenQ h 3)) = LinearMap.ker evalU :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hΦ₀_ker))
      (by rw [finrank_span_singleton hΦ₀_ne, hdim_kerU])
  have hH_fac : ∀ Ψ ∈ H, ∃ x : Qudit 3, ∀ s : Fin 4 → Fin 3, Ψ.val s = x (s 0) * Φ₀.val (Fin.tail s) := by
    intro Ψ hΨ
    have hmem_ker : ∀ a : Fin 3, (⟨fun t => Ψ.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ.2 a⟩ : GroundSpace1DOpenQ h 3) ∈
        LinearMap.ker evalU := fun a => by
      rw [LinearMap.mem_ker]; ext i; change uRep i ⬝ᵥ (fun t => Ψ.val (Fin.cons a t)) = 0
      have hm := hcomp (Pi.single a 1) (bU i).val (bU i).2; rw [Submodule.mem_span_singleton] at hm; rcases hm with ⟨α, hα⟩
      have hdiff : mulLQ (Pi.single a 1) (uRep i) - α • w_rep ∈ QuadIdeal R 4 := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change (QuadIdeal R 4).mkQ (mulLQ (Pi.single a 1) (uRep i) - α • w_rep) = 0
        rw [map_sub, map_smul, hw_rep]
        change algMulL R 3 (Pi.single a 1) ((QuadIdeal R 3).mkQ (uRep i)) - α • w = 0
        rw [huRep i, ← hα, sub_self]
      have hdot0 := dotProduct_eq_zero_of_mem_quadIdeal h hdiff Ψ.2
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, show w_rep ⬝ᵥ Ψ.val = 0 from hΨ, mul_zero, sub_zero] at hdot0
      have hpair : mulLQ (Pi.single a 1) (uRep i) ⬝ᵥ Ψ.val = uRep i ⬝ᵥ (fun t => Ψ.val (Fin.cons a t)) := by
        let e4 : Fin 3 × (Fin 3 → Fin 3) ≃ (Fin 4 → Fin 3) :=
          { toFun := fun p => Fin.cons p.1 p.2, invFun := fun s => (s 0, Fin.tail s),
            left_inv := fun ⟨_, _⟩ => by ext <;> simp, right_inv := fun s => Fin.cons_self_tail s }
        rw [dotProduct, dotProduct, ← Fintype.sum_equiv e4 _ _ (fun _ => rfl), Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun t _ => by simp [e4, mulLQ]
        · intro a' _ ha'; refine Finset.sum_eq_zero fun t _ => by simp [e4, mulLQ, Pi.single_apply, ha']
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
      rwa [hpair] at hdot0
    have hget : ∀ a : Fin 3, ∃ α : ℂ, (⟨fun t => Ψ.val (Fin.cons a t), cons_mem_groundSpace1DOpenQ Ψ.2 a⟩ :
        GroundSpace1DOpenQ h 3) = α • Φ₀ := fun a => by
      have hm := hmem_ker a; rw [← hkerU_eq, Submodule.mem_span_singleton] at hm
      rcases hm with ⟨α, hα⟩; exact ⟨α, hα.symm⟩
    choose x hx using hget; refine ⟨x, fun s => ?_⟩
    simpa [Fin.cons_self_tail] using congr_fun (congr_arg Subtype.val (hx (s 0))) (Fin.tail s)
  let H' : Submodule ℂ (QState 3 (Fin 4)) := H.map (GroundSpace1DOpenQ h 4).subtype
  have hdimH' : 2 ≤ Module.finrank ℂ H' := by
    rw [← (Submodule.equivMapOfInjective (GroundSpace1DOpenQ h 4).subtype Subtype.val_injective H).finrank_eq]; exact hdimH
  let bH' := Module.finBasis ℂ H'
  obtain ⟨Ψ₀, hΨ₀_H, hΨ₀_eq⟩ := (bH' ⟨0, by omega⟩).2
  obtain ⟨Ψ₁, hΨ₁_H, hΨ₁_eq⟩ := (bH' ⟨1, by omega⟩).2
  obtain ⟨x₀, hx₀⟩ := hH_fac Ψ₀ hΨ₀_H
  obtain ⟨x₁, hx₁⟩ := hH_fac Ψ₁ hΨ₁_H
  have hx_li : LinearIndependent ℂ ![x₀, x₁] := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
    have hdep : g 0 • bH' ⟨0, by omega⟩ + g 1 • bH' ⟨1, by omega⟩ = 0 := by
      apply Subtype.ext; ext s
      have ha := congr_fun hg (s 0)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at ha
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Submodule.coe_zero, Pi.zero_apply, ← hΨ₀_eq, ← hΨ₁_eq, Submodule.coe_subtype, hx₀ s, hx₁ s]
      linear_combination Φ₀.val (Fin.tail s) * ha
    let idx2 : Fin 2 → Fin (Module.finrank ℂ H') := fun i => ⟨i.val, by omega⟩
    have hidx2_inj : Function.Injective idx2 := fun i j hij =>
      Fin.ext (congr_arg (Fin.val : Fin (Module.finrank ℂ H') → ℕ) hij)
    have hli01 : LinearIndependent ℂ (bH' ∘ idx2) := bH'.linearIndependent.comp idx2 hidx2_inj
    have hsum0 : ∑ i : Fin 2, g i • (bH' ∘ idx2) i = 0 := by
      rw [Fin.sum_univ_two]; exact hdep
    exact Fintype.linearIndependent_iff.mp hli01 g hsum0
  let X2 : Submodule ℂ (Qudit 3) := Submodule.span ℂ (Set.range ![x₀, x₁])
  have hX2_dim : Module.finrank ℂ X2 = 2 := by rw [finrank_span_eq_card hx_li, Fintype.card_fin]
  let L0 : Submodule ℂ (Qudit 3) := Submodule.span ℂ { r : Qudit 3 | ∃ b c : Fin 3, r = fun a => Φ₀.val ![a, b, c] }
  have hX2_L0 : ∀ x ∈ X2, ∀ r ∈ L0, tensorVecQ x r ∈ opKerQ h := by
    have hgen : ∀ (i : Fin 2) (b c : Fin 3), tensorVecQ (![x₀, x₁] i) (fun d => Φ₀.val ![d, b, c]) ∈ opKerQ h := fun i b c => by
      fin_cases i
      · have hsat := (applyTwoSiteQ_eq_zero_iff h (by decide : (0 : Fin 4) ≠ ⟨1, by decide⟩) Ψ₀.val).mp (Ψ₀.2 0 (by decide)) ![b, b, b, c]
        convert hsat using 1; ext ⟨a, d⟩; simp only [sliceQ, tensorVecQ]
        have hset : setTwoQ ![b, b, b, c] 0 ⟨1, by decide⟩ a d = ![a, d, b, c] := by funext k; fin_cases k <;> simp [setTwoQ]
        have htail : Fin.tail ![a, d, b, c] = ![d, b, c] := by funext k; fin_cases k <;> rfl
        rw [hset]; simpa [htail] using (hx₀ ![a, d, b, c]).symm
      · have hsat := (applyTwoSiteQ_eq_zero_iff h (by decide : (0 : Fin 4) ≠ ⟨1, by decide⟩) Ψ₁.val).mp (Ψ₁.2 0 (by decide)) ![b, b, b, c]
        convert hsat using 1; ext ⟨a, d⟩; simp only [sliceQ, tensorVecQ]
        have hset : setTwoQ ![b, b, b, c] 0 ⟨1, by decide⟩ a d = ![a, d, b, c] := by funext k; fin_cases k <;> simp [setTwoQ]
        have htail : Fin.tail ![a, d, b, c] = ![d, b, c] := by funext k; fin_cases k <;> rfl
        rw [hset]; simpa [htail] using (hx₁ ![a, d, b, c]).symm
    intro x hx r hr
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
      · rintro _ ⟨b, c, rfl⟩; exact hgen i b c
      · convert (opKerQ h).zero_mem using 1; ext ⟨a, d⟩; simp [tensorVecQ]
      · intro u v _ _ hu hv
        have heq : tensorVecQ (![x₀, x₁] i) (u + v) = tensorVecQ (![x₀, x₁] i) u + tensorVecQ (![x₀, x₁] i) v := by ext ⟨a, d⟩; simp [tensorVecQ, mul_add]
        rw [heq]; exact (opKerQ h).add_mem hu hv
      · intro α u _ hu
        have heq : tensorVecQ (![x₀, x₁] i) (α • u) = α • tensorVecQ (![x₀, x₁] i) u := by ext ⟨a, d⟩; simp [tensorVecQ]; ring
        rw [heq]; exact (opKerQ h).smul_mem α hu
    · convert (opKerQ h).zero_mem using 1; ext ⟨a, d⟩; simp [tensorVecQ]
    · intro u v _ _ hu hv
      have heq : tensorVecQ (u + v) r = tensorVecQ u r + tensorVecQ v r := by ext ⟨a, d⟩; simp [tensorVecQ, add_mul]
      rw [heq]; exact (opKerQ h).add_mem hu hv
    · intro α u _ hu
      have heq : tensorVecQ (α • u) r = α • tensorVecQ u r := by ext ⟨a, d⟩; simp [tensorVecQ]; ring
      rw [heq]; exact (opKerQ h).smul_mem α hu
  have hL0_pos : 0 < Module.finrank ℂ L0 := by
    have hex : ∃ s : Fin 3 → Fin 3, Φ₀.val s ≠ 0 := by by_contra hall; push Not at hall; exact hΦ₀_ne (Subtype.ext (funext hall))
    rcases hex with ⟨s, hs⟩; rw [Module.finrank_pos_iff]
    refine ⟨⟨⟨fun a => Φ₀.val ![a, s 1, s 2], Submodule.subset_span ⟨s 1, s 2, rfl⟩⟩, 0, fun e => hs ?_⟩⟩
    have hs' : ![s 0, s 1, s 2] = s := by funext k; fin_cases k <;> rfl
    simpa [hs'] using congr_fun (congr_arg Subtype.val e) (s 0)
  by_cases hL0_ge2 : 2 ≤ Module.finrank ℂ L0
  · have hinf_pos : 0 < Module.finrank ℂ ↥(X2 ⊓ L0) := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq X2 L0
      have hle3 : Module.finrank ℂ ↥(X2 ⊔ L0) ≤ 3 := (Submodule.finrank_le _).trans (by simp [Qudit])
      omega
    have hinf_ne : X2 ⊓ L0 ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hinf_pos; omega
    obtain ⟨u, ⟨huX, huL⟩, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
    exact (prodStateQ_ff_all_geometries h ⟨u, hu_ne, hX2_L0 u huX u huL⟩).1
  · have hL0_1 : Module.finrank ℂ L0 = 1 := by omega
    have hL0_ne : L0 ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hL0_1; omega
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0_ne
    have hL0_eq : Submodule.span ℂ ({v} : Set (Qudit 3)) = L0 :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem))
        (by rw [finrank_span_singleton hv_ne, hL0_1])
    have hΦ0_col : ∀ b c : Fin 3, ∃ α : ℂ, (fun a => Φ₀.val ![a, b, c]) = α • v := fun b c => by
      have hm : (fun a => Φ₀.val ![a, b, c]) ∈ Submodule.span ℂ ({v} : Set _) := hL0_eq.symm ▸ Submodule.subset_span ⟨b, c, rfl⟩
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
      have hsat := (applyTwoSiteQ_eq_zero_iff h (by decide : (1 : Fin 3) ≠ ⟨2, by decide⟩) Φ₀.val).mp (Φ₀.2 1 (by decide)) ![a₀, a₀, a₀]
      have hslice : sliceQ Φ₀.val 1 ⟨2, by decide⟩ ![a₀, a₀, a₀] = v a₀ • k0 := by
        ext ⟨b, c⟩; simp only [sliceQ, Pi.smul_apply, smul_eq_mul]
        have hset : setTwoQ ![a₀, a₀, a₀] 1 ⟨2, by decide⟩ b c = ![a₀, b, c] := by funext k; fin_cases k <;> simp [setTwoQ]
        rw [hset, hΦ0_vk]
      rw [hslice] at hsat; have hinv := (opKerQ h).smul_mem (v a₀)⁻¹ hsat
      rwa [smul_smul, inv_mul_cancel₀ ha₀, one_smul] at hinv
    have hXv_le : ∀ x ∈ X2, tensorVecQ x v ∈ opKerQ h := fun x hx => hX2_L0 x hx v hv_mem
    by_cases hvX : v ∈ X2
    · exact (prodStateQ_ff_all_geometries h ⟨v, hv_ne, hXv_le v hvX⟩).1
    · let Lk0 : Submodule ℂ (Qudit 3) := Submodule.span ℂ (Set.range fun c : Fin 3 => (fun b : Fin 3 => k0 (b, c)))
      have hv_Lk0 : ∀ y ∈ Lk0, tensorVecQ v y ∈ opKerQ h := by
        intro y hy; refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨c, rfl⟩
          have hsat := (applyTwoSiteQ_eq_zero_iff h (by decide : (0 : Fin 3) ≠ ⟨1, by decide⟩) Φ₀.val).mp (Φ₀.2 0 (by decide)) ![c, c, c]
          convert hsat using 1; ext ⟨a, b⟩; simp only [sliceQ, tensorVecQ]
          have hset : setTwoQ ![c, c, c] 0 ⟨1, by decide⟩ a b = ![a, b, c] := by funext k; fin_cases k <;> simp [setTwoQ]
          rw [hset, hΦ0_vk]
        · convert (opKerQ h).zero_mem using 1; ext ⟨a, b⟩; simp [tensorVecQ]
        · intro u₁ u₂ _ _ h1 h2
          have heq : tensorVecQ v (u₁ + u₂) = tensorVecQ v u₁ + tensorVecQ v u₂ := by ext ⟨a, b⟩; simp [tensorVecQ, mul_add]
          rw [heq]; exact (opKerQ h).add_mem h1 h2
        · intro α u₁ _ h1
          have heq : tensorVecQ v (α • u₁) = α • tensorVecQ v u₁ := by ext ⟨a, b⟩; simp [tensorVecQ]; ring
          rw [heq]; exact (opKerQ h).smul_mem α h1
      have hLk0_pos : 0 < Module.finrank ℂ Lk0 := by
        have hex : ∃ b c : Fin 3, k0 (b, c) ≠ 0 := by by_contra hall; push Not at hall; exact hk0_ne (by ext ⟨b, c⟩; exact hall b c)
        rcases hex with ⟨b, c, hbc⟩; rw [Module.finrank_pos_iff]
        exact ⟨⟨⟨fun d => k0 (d, c), Submodule.subset_span ⟨c, rfl⟩⟩, 0, fun e => hbc (congr_fun (congr_arg Subtype.val e) b)⟩⟩
      by_cases hLk0_ge2 : 2 ≤ Module.finrank ℂ Lk0
      · -- `dim Lk0 ≥ 2` and `dim X2 = 2` inside `ℂ³` → `X2 ⊓ Lk0 ≠ ⊥` → period-2 `(u, v)`!
        have hinf_pos : 0 < Module.finrank ℂ ↥(X2 ⊓ Lk0) := by
          have hsum := Submodule.finrank_sup_add_finrank_inf_eq X2 Lk0
          have hle3 : Module.finrank ℂ ↥(X2 ⊔ Lk0) ≤ 3 := (Submodule.finrank_le _).trans (by simp [Qudit])
          omega
        have hinf_ne : X2 ⊓ Lk0 ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hinf_pos; omega
        obtain ⟨u, ⟨huX, huL⟩, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
        exact period2_prodState_imp_ff hu_ne hv_ne (hXv_le u huX) (hv_Lk0 u huL)
      · -- `dim Lk0 = 1`: rank-free 4-state contradiction in `G_3`!
        have hLk0_1 : Module.finrank ℂ Lk0 = 1 := by omega
        have hLk0_ne : Lk0 ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hLk0_1; omega
        obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLk0_ne
        have hLk0_eq : Submodule.span ℂ ({u} : Set (Qudit 3)) = Lk0 :=
          Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem))
            (by rw [finrank_span_singleton hu_ne, hLk0_1])
        have hk0_col : ∀ c : Fin 3, ∃ α : ℂ, (fun b => k0 (b, c)) = α • u := fun c => by
          have hm : (fun b => k0 (b, c)) ∈ Submodule.span ℂ ({u} : Set _) := hLk0_eq.symm ▸ Submodule.subset_span ⟨c, rfl⟩
          rw [Submodule.mem_span_singleton] at hm; rcases hm with ⟨α, hα⟩; exact ⟨α, hα.symm⟩
        choose w0 hw0 using hk0_col
        have hk0_uw : ∀ b c : Fin 3, k0 (b, c) = u b * w0 c := fun b c => by
          simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using congr_fun (hw0 c) b
        have hw0_ne : w0 ≠ 0 := fun h0 => hk0_ne (by ext ⟨b, c⟩; rw [hk0_uw, h0]; simp)
        have hvu_mem : tensorVecQ v u ∈ opKerQ h := hv_Lk0 u hu_mem
        have huw_mem : tensorVecQ u w0 ∈ opKerQ h := by convert hk0_mem using 1; ext ⟨b, c⟩; exact (hk0_uw b c).symm
        by_cases huX : u ∈ X2
        · exact period2_prodState_imp_ff hu_ne hv_ne (hXv_le u huX) hvu_mem
        · have hX2_top : X2 ⊔ Submodule.span ℂ ({v} : Set (Qudit 3)) = ⊤ := by
            apply Submodule.eq_top_of_finrank_eq
            have hlt : Module.finrank ℂ X2 < Module.finrank ℂ ↥(X2 ⊔ Submodule.span ℂ ({v} : Set (Qudit 3))) :=
              Submodule.finrank_lt_finrank_of_lt
                (lt_of_le_of_ne (le_sup_left : X2 ≤ X2 ⊔ Submodule.span ℂ ({v} : Set (Qudit 3))) fun heq => by
                  have hv_mem : v ∈ X2 ⊔ Submodule.span ℂ ({v} : Set (Qudit 3)) :=
                    Submodule.mem_sup_right (Submodule.subset_span rfl)
                  rw [← heq] at hv_mem; exact hvX hv_mem)
            have hle3 : Module.finrank ℂ ↥(X2 ⊔ Submodule.span ℂ ({v} : Set (Qudit 3))) ≤ 3 := (Submodule.finrank_le _).trans (by simp [Qudit])
            have h3' : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
            rw [h3']; omega
          have hX2_compl : IsCompl X2 (Submodule.span ℂ ({v} : Set (Qudit 3))) := by
            refine ⟨?_, by rw [codisjoint_iff, hX2_top]⟩
            rw [disjoint_iff, eq_bot_iff]; intro x ⟨hxX, hxV⟩
            change x ∈ Submodule.span ℂ ({v} : Set (Qudit 3)) at hxV
            rw [Submodule.mem_span_singleton] at hxV; rcases hxV with ⟨α, rfl⟩
            by_cases hα : α = 0
            · rw [hα, zero_smul]; rfl
            · exfalso; apply hvX; have h1 := X2.smul_mem α⁻¹ hxX; rwa [smul_smul, inv_mul_cancel₀ hα, one_smul] at h1
          let bV1 : Module.Basis (Fin 1) ℂ (Submodule.span ℂ ({v} : Set (Qudit 3))) :=
            Module.Basis.mk (v := fun _ : Fin 1 => ⟨v, Submodule.subset_span rfl⟩)
              (by rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i; simp only [Fin.sum_univ_one] at hg
                  exact (smul_eq_zero.mp (congr_arg Subtype.val hg)).resolve_right hv_ne)
              (by rintro ⟨x, hx⟩ _
                  rw [Submodule.mem_span_singleton] at hx; rcases hx with ⟨α, rfl⟩
                  have heq : (⟨α • v, Submodule.smul_mem _ α (Submodule.subset_span rfl)⟩ :
                      Submodule.span ℂ ({v} : Set (Qudit 3))) = α • ⟨v, Submodule.subset_span rfl⟩ := rfl
                  rw [heq]
                  exact Submodule.smul_mem _ α (Submodule.subset_span (Set.mem_range_self (0 : Fin 1))))
          let φX : Qudit 3 →ₗ[ℂ] ℂ :=
            bV1.coord 0 ∘ₗ LinearMap.snd ℂ X2 _ ∘ₗ (Submodule.prodEquivOfIsCompl X2 _ hX2_compl).symm.toLinearMap
          have hφX_X : ∀ x ∈ X2, φX x = 0 := fun x hx => by
            have h1 : (Submodule.prodEquivOfIsCompl X2 _ hX2_compl).symm x = (⟨x, hx⟩, 0) :=
              (Submodule.prodEquivOfIsCompl X2 _ hX2_compl).injective (by rw [LinearEquiv.apply_symm_apply]; simp)
            change bV1.coord 0 ((LinearMap.snd ℂ X2 _) ((Submodule.prodEquivOfIsCompl X2 _ hX2_compl).symm x)) = 0
            rw [h1, LinearMap.snd_apply, map_zero]
          have hφX_v : φX v = 1 := by
            have h1 : (Submodule.prodEquivOfIsCompl X2 _ hX2_compl).symm v = (0, bV1 0) :=
              (Submodule.prodEquivOfIsCompl X2 _ hX2_compl).injective (by rw [LinearEquiv.apply_symm_apply]; simp [bV1])
            change bV1.coord 0 ((LinearMap.snd ℂ X2 _) ((Submodule.prodEquivOfIsCompl X2 _ hX2_compl).symm v)) = 1
            rw [h1, LinearMap.snd_apply]; simp
          have hdecomp_X : ∀ z : Qudit 3, z - φX z • v ∈ X2 := fun z => by
            set pr := (Submodule.prodEquivOfIsCompl X2 _ hX2_compl).symm z
            have hsum : (pr.1 : Qudit 3) + (pr.2 : Qudit 3) = z := by
              have := (Submodule.prodEquivOfIsCompl X2 _ hX2_compl).apply_symm_apply z; simpa [pr] using this
            have hp2 : (pr.2 : Qudit 3) = φX z • v := by
              have hr := (bV1.sum_repr pr.2).symm; rw [Fin.sum_univ_one] at hr; simpa [φX, pr, bV1] using congr_arg Subtype.val hr
            have heq : z - φX z • v = pr.1.val := by rw [← hp2, ← hsum, add_sub_cancel_right]
            rw [heq]; exact pr.1.2
          let α₀ : ℂ := φX u; let x_u : Qudit 3 := u - α₀ • v
          have hx_u_mem : x_u ∈ X2 := hdecomp_X u
          have hα₀_ne : α₀ ≠ 0 := fun h0 => huX (by simpa [x_u, h0] using hx_u_mem)
          by_cases hxu_zero : x_u = 0
          · have huv_eq : u = α₀ • v := sub_eq_zero.mp hxu_zero
            have hvv : tensorVecQ v v ∈ opKerQ h := by
              have h1 := (opKerQ h).smul_mem α₀⁻¹ hvu_mem
              convert h1 using 1; ext ⟨a, b⟩; simp [tensorVecQ, huv_eq]; field_simp [hα₀_ne]
            exact (prodStateQ_ff_all_geometries h ⟨v, hv_ne, hvv⟩).1
          · let γ : ℂ := φX w0; let x_w : Qudit 3 := w0 - γ • v
            have hx_w_mem : x_w ∈ X2 := hdecomp_X w0
            by_cases hxw_zero : x_w = 0
            · have hγ_ne : γ ≠ 0 := fun h0 => hw0_ne (by simpa [x_w, h0] using hxw_zero)
              have hw_eq : w0 = γ • v := sub_eq_zero.mp hxw_zero
              have huv_K : tensorVecQ u v ∈ opKerQ h := by
                have h1 := (opKerQ h).smul_mem γ⁻¹ huw_mem
                convert h1 using 1; ext ⟨a, b⟩; simp [tensorVecQ, hw_eq]; field_simp [hγ_ne]
              have hvv : tensorVecQ v v ∈ opKerQ h := by
                have h1 := (opKerQ h).smul_mem α₀⁻¹ ((opKerQ h).sub_mem huv_K (hXv_le x_u hx_u_mem))
                convert h1 using 1; ext ⟨a, b⟩; simp [tensorVecQ, x_u]; field_simp [hα₀_ne]; ring
              exact (prodStateQ_ff_all_geometries h ⟨v, hv_ne, hvv⟩).1
            · exfalso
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
                · convert (opKerQ h).smul_mem (u (t 2)) (hXv_le x₀ (Submodule.subset_span ⟨0, rfl⟩)) using 1; ext ⟨a, b⟩; simp [sliceQ, setTwoQ, tensorVecQ, Θ0]; ring
                · convert (opKerQ h).smul_mem (x₀ (t 0)) hvu_mem using 1; ext ⟨a, b⟩; simp [sliceQ, setTwoQ, tensorVecQ, Θ0]; ring
                · simp at hi
              have hΘ1_mem : Θ1 ∈ GroundSpace1DOpenQ h 3 := fun i hi => by
                have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
                rw [applyTwoSiteQ_eq_zero_iff h hne]; intro t; fin_cases i
                · convert (opKerQ h).smul_mem (u (t 2)) (hXv_le x₁ (Submodule.subset_span ⟨1, rfl⟩)) using 1; ext ⟨a, b⟩; simp [sliceQ, setTwoQ, tensorVecQ, Θ1]; ring
                · convert (opKerQ h).smul_mem (x₁ (t 0)) hvu_mem using 1; ext ⟨a, b⟩; simp [sliceQ, setTwoQ, tensorVecQ, Θ1]; ring
                · simp at hi
              have hΘ2_mem : Θ2 ∈ GroundSpace1DOpenQ h 3 := fun i hi => by
                have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
                rw [applyTwoSiteQ_eq_zero_iff h hne]; intro t; fin_cases i
                · convert (opKerQ h).smul_mem (w0 (t 2)) hvu_mem using 1; ext ⟨a, b⟩; simp [sliceQ, setTwoQ, tensorVecQ, Θ2]; ring
                · convert (opKerQ h).smul_mem (v (t 0)) huw_mem using 1; ext ⟨a, b⟩; simp [sliceQ, setTwoQ, tensorVecQ, Θ2]; ring
                · simp at hi
              have hΘ3_mem : Θ3 ∈ GroundSpace1DOpenQ h 3 := fun i hi => by
                have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
                rw [applyTwoSiteQ_eq_zero_iff h hne]; intro t; fin_cases i
                · have hcomb := (opKerQ h).sub_mem ((opKerQ h).sub_mem huw_mem ((opKerQ h).smul_mem γ hvu_mem)) ((opKerQ h).smul_mem γ (hXv_le x_u hx_u_mem))
                  convert (opKerQ h).smul_mem (v (t 2)) hcomb using 1; ext ⟨a, b⟩; simp [sliceQ, setTwoQ, tensorVecQ, Θ3]; ring
                · let y_t0 : Qudit 3 := (v (t 0) * α₀ + x_u (t 0)) • x_w - (v (t 0) * γ) • x_u
                  convert hXv_le y_t0 (X2.sub_mem (X2.smul_mem _ hx_w_mem) (X2.smul_mem _ hx_u_mem)) using 1
                  ext ⟨b, c⟩; simp only [sliceQ, tensorVecQ, Θ3, y_t0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
                  have hu0 : u (t 0) = α₀ * v (t 0) + x_u (t 0) := by simpa using congr_fun hu_eq (t 0)
                  have hub : u b = α₀ * v b + x_u b := by simpa using congr_fun hu_eq b
                  have hwb : w0 b = γ * v b + x_w b := by simpa using congr_fun hw_eq b
                  have hs0 : ∀ (p1 : 1 < 3) (p2 : 1 + 1 < 3), setTwoQ t ⟨1, p1⟩ ⟨1 + 1, p2⟩ b c 0 = t 0 := fun _ _ => by simp [setTwoQ]
                  have hs1 : ∀ (p1 : 1 < 3) (p2 : 1 + 1 < 3), setTwoQ t ⟨1, p1⟩ ⟨1 + 1, p2⟩ b c 1 = b := fun _ _ => by simp [setTwoQ]
                  have hs2 : ∀ (p1 : 1 < 3) (p2 : 1 + 1 < 3), setTwoQ t ⟨1, p1⟩ ⟨1 + 1, p2⟩ b c 2 = c := fun _ _ => by simp [setTwoQ]
                  rw [hs0, hs1, hs2, hu0, hub, hwb]; ring
                · simp at hi
              let Θvec : Fin 4 → GroundSpace1DOpenQ h 3 := ![⟨Θ0, hΘ0_mem⟩, ⟨Θ1, hΘ1_mem⟩, ⟨Θ2, hΘ2_mem⟩, ⟨Θ3, hΘ3_mem⟩]
              have hΘ_li : LinearIndependent ℂ Θvec := by
                rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_four] at hg
                have hval : ∀ a b c : Fin 3, g 0 * Θ0 ![a, b, c] + g 1 * Θ1 ![a, b, c] + g 2 * Θ2 ![a, b, c] + g 3 * Θ3 ![a, b, c] = 0 :=
                  fun a b c => by simpa [Θvec] using congr_fun (congr_arg Subtype.val hg) ![a, b, c]
                have hg2 : g 2 = 0 := by
                  have hex_w : ∃ c₀ : Fin 3, w0 c₀ ≠ 0 := by by_contra hall; push Not at hall; exact hw0_ne (funext hall)
                  rcases hex_w with ⟨c₀, hc₀⟩
                  have hstep1 : ∀ b : Fin 3, g 2 * u b * w0 c₀ + g 3 * (α₀ * x_w b - γ * x_u b) * v c₀ = 0 := fun b => by
                    have h0 : φX (fun a => g 0 * Θ0 ![a, b, c₀] + g 1 * Θ1 ![a, b, c₀] + g 2 * Θ2 ![a, b, c₀] + g 3 * Θ3 ![a, b, c₀]) = 0 := by
                      rw [show (fun a => g 0 * Θ0 ![a, b, c₀] + g 1 * Θ1 ![a, b, c₀] + g 2 * Θ2 ![a, b, c₀] + g 3 * Θ3 ![a, b, c₀]) = 0 from
                        funext fun a => hval a b c₀, map_zero]
                    have hexp : (fun a => g 0 * Θ0 ![a, b, c₀] + g 1 * Θ1 ![a, b, c₀] + g 2 * Θ2 ![a, b, c₀] + g 3 * Θ3 ![a, b, c₀]) =
                        (g 0 * v b * u c₀) • x₀ + (g 1 * v b * u c₀) • x₁ +
                        (g 2 * u b * w0 c₀ + g 3 * (α₀ * x_w b - γ * x_u b) * v c₀) • v + (g 3 * x_w b * v c₀) • x_u := by
                      ext a; have hua : u a = α₀ * v a + x_u a := by simpa using congr_fun hu_eq a
                      have hub : u b = α₀ * v b + x_u b := by simpa using congr_fun hu_eq b
                      have hwb : w0 b = γ * v b + x_w b := by simpa using congr_fun hw_eq b
                      simp only [Θ0, Θ1, Θ2, Θ3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
                        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hua, hub, hwb]; ring
                    rw [hexp, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
                      hφX_X x₀ (Submodule.subset_span ⟨0, rfl⟩), hφX_X x₁ (Submodule.subset_span ⟨1, rfl⟩), hφX_X x_u hx_u_mem, hφX_v] at h0
                    simpa using h0
                  have hstep2 : φX (fun b => g 2 * u b * w0 c₀ + g 3 * (α₀ * x_w b - γ * x_u b) * v c₀) = 0 := by
                    rw [show (fun b => g 2 * u b * w0 c₀ + g 3 * (α₀ * x_w b - γ * x_u b) * v c₀) = 0 from funext hstep1, map_zero]
                  have hexp2 : (fun b => g 2 * u b * w0 c₀ + g 3 * (α₀ * x_w b - γ * x_u b) * v c₀) =
                      (g 2 * w0 c₀) • u + (g 3 * α₀ * v c₀) • x_w - (g 3 * γ * v c₀) • x_u := by ext b; simp; ring
                  rw [hexp2, map_sub, map_add, map_smul, map_smul, map_smul, hφX_X x_w hx_w_mem, hφX_X x_u hx_u_mem] at hstep2
                  have hmul : g 2 * w0 c₀ * α₀ = 0 := by simpa [α₀] using hstep2
                  exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hα₀_ne)).resolve_right hc₀
                have hg3 : g 3 = 0 := by
                  let bX : Module.Basis (Fin 2) ℂ X2 := Module.Basis.span hx_li
                  have hex_j : ∃ j : Fin 2, bX.repr ⟨x_u, hx_u_mem⟩ j ≠ 0 := by
                    by_contra hall; push Not at hall
                    have h0 : bX.repr ⟨x_u, hx_u_mem⟩ = 0 := Finsupp.ext fun j => hall j
                    exact hxu_zero (congr_arg Subtype.val (bX.repr.injective (h0.trans (map_zero bX.repr).symm)))
                  rcases hex_j with ⟨j, hj⟩
                  let projX : Qudit 3 →ₗ[ℂ] X2 := LinearMap.fst ℂ X2 _ ∘ₗ (Submodule.prodEquivOfIsCompl X2 _ hX2_compl).symm.toLinearMap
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
                  have hψu_u : ψu u = 0 := by rw [hu_eq, map_add, map_smul]; simp [ψu, hφX_v, hψxu_v, hφX_X x_u hx_u_mem, hψxu_xu]
                  have hstep : ∀ a b : Fin 3, g 3 * (u a * w0 b - γ * (v a * u b) - γ * (x_u a * v b)) = 0 := fun a b => by
                    have h0 : ψu (fun c => g 0 * Θ0 ![a, b, c] + g 1 * Θ1 ![a, b, c] + g 2 * Θ2 ![a, b, c] + g 3 * Θ3 ![a, b, c]) = 0 := by
                      rw [show (fun c => g 0 * Θ0 ![a, b, c] + g 1 * Θ1 ![a, b, c] + g 2 * Θ2 ![a, b, c] + g 3 * Θ3 ![a, b, c]) = 0 from
                        funext fun c => hval a b c, map_zero]
                    have hexp : (fun c => g 0 * Θ0 ![a, b, c] + g 1 * Θ1 ![a, b, c] + g 2 * Θ2 ![a, b, c] + g 3 * Θ3 ![a, b, c]) =
                        (g 0 * x₀ a * v b + g 1 * x₁ a * v b) • u + (g 3 * (u a * w0 b - γ * (v a * u b) - γ * (x_u a * v b))) • v := by
                      ext c; simp [Θ0, Θ1, Θ2, Θ3, hg2]; ring
                    rw [hexp, map_add, map_smul, map_smul, hψu_u, hψu_v] at h0; simpa using h0
                  have hex_xw : ∃ b₀ : Fin 3, x_w b₀ ≠ 0 := by by_contra hall; push Not at hall; exact hxw_zero (funext hall)
                  rcases hex_xw with ⟨b₀, hb₀⟩
                  have h0 : ψxu (fun a => g 3 * (u a * w0 b₀ - γ * (v a * u b₀) - γ * (x_u a * v b₀))) = 0 := by
                    rw [show (fun a => g 3 * (u a * w0 b₀ - γ * (v a * u b₀) - γ * (x_u a * v b₀))) = 0 from funext fun a => hstep a b₀, map_zero]
                  have hexp : (fun a => g 3 * (u a * w0 b₀ - γ * (v a * u b₀) - γ * (x_u a * v b₀))) =
                      (g 3 * w0 b₀) • u - (g 3 * γ * u b₀) • v - (g 3 * γ * v b₀) • x_u := by ext a; simp; ring
                  have hψxu_u : ψxu u = 1 := by rw [hu_eq, map_add, map_smul, hψxu_v, hψxu_xu]; simp
                  rw [hexp, map_sub, map_sub, map_smul, map_smul, map_smul, hψxu_u, hψxu_v, hψxu_xu] at h0
                  have hmul : g 3 * x_w b₀ = 0 := by
                    have hwb : w0 b₀ = γ * v b₀ + x_w b₀ := by simpa using congr_fun hw_eq b₀
                    simp only [smul_eq_mul, mul_one, mul_zero, sub_zero, hwb] at h0; linear_combination h0
                  exact (mul_eq_zero.mp hmul).resolve_right hb₀
                have hex_u : ∃ c₀ : Fin 3, u c₀ ≠ 0 := by by_contra hall; push Not at hall; exact hu_ne (funext hall)
                rcases hex_u with ⟨c₀, hc₀⟩
                have hx01 : g 0 • x₀ + g 1 • x₁ = 0 := by
                  ext a; have h1 := hval a a₀ c₀
                  simp only [Θ0, Θ1, Θ2, Θ3, hg2, hg3, zero_mul, add_zero, Matrix.cons_val_zero,
                    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1
                  have hfac : (g 0 * x₀ a + g 1 * x₁ a) * (v a₀ * u c₀) = 0 := by linear_combination h1
                  simpa using (mul_eq_zero.mp hfac).resolve_right (mul_ne_zero ha₀ hc₀)
                have hg01 := Fintype.linearIndependent_iff.mp hx_li ![g 0, g 1] (by rw [Fin.sum_univ_two]; exact hx01)
                intro i; fin_cases i; exact hg01 0; exact hg01 1; exact hg2; exact hg3
              have hcard := hΘ_li.fintype_card_le_finrank
              rw [hdim3, Fintype.card_fin] at hcard; omega

set_option maxHeartbeats 1200000 in
/-- **Unconditional `so₃` Elimination at `(dim K = 5, g_3 = 3, g_4 = 3, IsFF1DOpenQ h 6)`**:
    Uses `so3_mul_subspace_dim_le_five_classify` to confine all site-0 fibers of `G_3(h)` to a
    2-dimensional qubit subspace `S₂ = r₀^⊥`, then restricts `Ω ∈ G_6` to its first 4 sites
    inside `opKerQ h ⊓ tensorSubspace S₂ S₂` and closes via Wave 1 (`dim ≤ 2`) / Wave 3 (`dim ≥ 3`)! -/
theorem qutrit_dimK_five_g3_three_so3_ff (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 5)
    (hdim3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 3)
    (hdim4 : Module.finrank ℂ (GroundSpace1DOpenQ h 4) = 3)
    (h6 : IsFF1DOpenQ h 6)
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
  let φLin : Qudit 3 →ₗ[ℂ] Qudit 3 :=
    { toFun := fun z => ![(P * ML z * Q) 2 1, (P * ML z * Q) 0 2, (P * ML z * Q) 1 0]
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp [map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp [map_smul] }
  have hφ_eq : ∀ z : Qudit 3, P * ML z * Q = skewMat3_r4 (φLin z) := fun z => skewMat3_r4_of_skew _ (hskew z)
  by_cases hφ_inj : Function.Injective φLin
  · have hφ_bij : Function.Bijective φLin := ⟨hφ_inj, by
      have hrn := LinearMap.finrank_range_add_finrank_ker φLin
      rw [LinearMap.ker_eq_bot.mpr hφ_inj, finrank_bot, add_zero] at hrn
      exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrn)⟩
    let φ : Qudit 3 ≃ₗ[ℂ] Qudit 3 := LinearEquiv.ofBijective φLin hφ_bij
    by_cases hKR2 : Module.finrank ℂ (sliceSpanR3 h) ≤ 2
    · exact sliceSpanR3_dim_le_two_imp_ff h hKR2 (isFF1DOpenQ_mono (by decide : 5 ≤ 6) h6)
    · have hex_dual_basis : ∀ (L : ℕ) (b : Module.Basis (Fin 3) ℂ (QuadAlg R L)),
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
          rw [injective_iff_map_eq_zero]; intro ψ hψ; apply Subtype.ext; ext s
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
            change q - _ = 0; rw [hrhs, sub_self]
          have hdot0 := dotProduct_eq_zero_of_mem_quadIdeal h hdiff ψ.2
          rw [sub_dotProduct, sum_dotProduct] at hdot0
          have hsum0 : ∑ j : Fin 3, (b.repr q j • Classical.choose (Submodule.mkQ_surjective (QuadIdeal R L) (b j))) ⬝ᵥ ψ.val = 0 :=
            Finset.sum_eq_zero fun j _ => by
              rw [smul_dotProduct, smul_eq_mul,
                show Classical.choose (Submodule.mkQ_surjective (QuadIdeal R L) (b j)) ⬝ᵥ ψ.val = 0 from congr_fun hψ j,
                mul_zero]
          rw [hsum0, sub_zero] at hdot0; simpa [dotProduct, Pi.single_apply] using hdot0
        have hevA_bij : Function.Bijective evA := ⟨hevA_inj, by
          have hrn := LinearMap.finrank_range_add_finrank_ker evA
          rw [LinearMap.ker_eq_bot.mpr hevA_inj, finrank_bot, add_zero,
            finrank_groundSpace1DOpenQ_eq_finrank_quadAlg, Module.finrank_eq_card_basis b, Fintype.card_fin] at hrn
          exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by rw [hrn]; simp))⟩
        let eG := LinearEquiv.ofBijective evA hevA_bij
        refine ⟨fun i => eG.symm (Pi.single i 1), ?_, fun i j v hv => ?_⟩
        · rw [Fintype.linearIndependent_iff]; intro g hg
          have h1 := congr_arg eG hg; rw [map_sum, map_zero] at h1
          intro i; simpa [Finset.sum_apply, map_smul, Pi.single_apply, eG.apply_symm_apply] using congr_fun h1 i
        · have hdiff : v - Classical.choose (Submodule.mkQ_surjective (QuadIdeal R L) (b j)) ∈ QuadIdeal R L := by
            rw [← Submodule.Quotient.mk_eq_zero]
            change (QuadIdeal R L).mkQ (v - Classical.choose (Submodule.mkQ_surjective (QuadIdeal R L) (b j))) = 0
            rw [map_sub, hv, Classical.choose_spec (Submodule.mkQ_surjective (QuadIdeal R L) (b j)), sub_self]
          have hdot0 := dotProduct_eq_zero_of_mem_quadIdeal h hdiff (eG.symm (Pi.single i 1)).2
          rw [sub_dotProduct, sub_eq_zero] at hdot0; rw [hdot0]
          have h1 : eG (eG.symm (Pi.single i (1 : ℂ) : Fin 3 → ℂ)) j = (Pi.single i (1 : ℂ) : Fin 3 → ℂ) j :=
            congr_fun (eG.apply_symm_apply (Pi.single i (1 : ℂ) : Fin 3 → ℂ)) j
          change eG (eG.symm (Pi.single i (1 : ℂ) : Fin 3 → ℂ)) j = if i = j then 1 else 0
          rw [h1]; by_cases hij : i = j <;> simp [hij, eq_comm]
      obtain ⟨Φ_raw, hΦ_raw_li, hΦ_raw_dual⟩ := hex_dual_basis 3 b3
      obtain ⟨Ψ_raw, _, hΨ_raw_dual⟩ := hex_dual_basis 4 b4
      let Φ (j : Fin 3) : GroundSpace1DOpenQ h 3 := ∑ l : Fin 3, (Q⁻¹) j l • Φ_raw l
      let Ψ (k : Fin 3) : GroundSpace1DOpenQ h 4 := ∑ m : Fin 3, P k m • Ψ_raw m
      have hPsi_eq : ∀ (r k : Fin 3) (t : Fin 3 → Fin 3),
          ∑ a : Fin 3, (φ.symm (Pi.single r 1)) a * (Ψ k).val (Fin.cons a t) =
            ∑ j : Fin 3, (skewMat3_r4 (Pi.single r 1)) k j * (Φ j).val t := by
        intro r k t
        let qt : QuadAlg R 3 := (QuadIdeal R 3).mkQ (Pi.single t 1)
        let α : Fin 3 → ℂ := fun l => b3.repr qt l
        have hqt_rep : qt = ∑ l : Fin 3, α l • b3 l := (b3.sum_repr qt).symm
        have hlhs : ∑ a : Fin 3, (φ.symm (Pi.single r 1)) a * (Ψ k).val (Fin.cons a t) =
            mulLQ (φ.symm (Pi.single r 1)) (Pi.single t 1) ⬝ᵥ (Ψ k).val := by
          let e4 : Fin 3 × (Fin 3 → Fin 3) ≃ (Fin 4 → Fin 3) :=
            { toFun := fun p => Fin.cons p.1 p.2, invFun := fun s => (s 0, Fin.tail s),
              left_inv := fun ⟨_, _⟩ => by ext <;> simp, right_inv := fun s => Fin.cons_self_tail s }
          rw [dotProduct, ← Fintype.sum_equiv e4 _ _ (fun _ => rfl), Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single t]; · simp [e4, mulLQ]
          · intro t' _ ht'; simp [e4, mulLQ, ht']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hlhs]
        have hdot_Psi_raw : ∀ m : Fin 3,
            mulLQ (φ.symm (Pi.single r 1)) (Pi.single t 1) ⬝ᵥ (Ψ_raw m).val = (ML (φ.symm (Pi.single r 1)) *ᵥ α) m := fun m => by
          let q4 : QuadAlg R 4 := algMulL R 3 (φ.symm (Pi.single r 1)) qt
          have hq4_rep := (b4.sum_repr q4).symm
          have hdiff : mulLQ (φ.symm (Pi.single r 1)) (Pi.single t 1) -
              ∑ i : Fin 3, b4.repr q4 i • Classical.choose (Submodule.mkQ_surjective (QuadIdeal R 4) (b4 i)) ∈ QuadIdeal R 4 := by
            rw [← Submodule.Quotient.mk_eq_zero]
            change (QuadIdeal R 4).mkQ (mulLQ (φ.symm (Pi.single r 1)) (Pi.single t 1) -
              ∑ i : Fin 3, b4.repr q4 i • Classical.choose (Submodule.mkQ_surjective (QuadIdeal R 4) (b4 i))) = 0
            rw [map_sub, map_sum]
            change q4 - _ = 0
            have hrhs : ∑ i : Fin 3, (QuadIdeal R 4).mkQ (b4.repr q4 i •
                Classical.choose (Submodule.mkQ_surjective (QuadIdeal R 4) (b4 i))) = q4 := by
              conv_rhs => rw [hq4_rep]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_smul, Classical.choose_spec (Submodule.mkQ_surjective (QuadIdeal R 4) (b4 i))]
            rw [hrhs, sub_self]
          have h0 := dotProduct_eq_zero_of_mem_quadIdeal h hdiff (Ψ_raw m).2
          rw [sub_dotProduct, sum_dotProduct, sub_eq_zero] at h0; rw [h0]
          have hsum : ∑ i : Fin 3, (b4.repr q4 i • Classical.choose (Submodule.mkQ_surjective (QuadIdeal R 4) (b4 i))) ⬝ᵥ (Ψ_raw m).val = b4.repr q4 m := by
            rw [Finset.sum_eq_single m]
            · rw [smul_dotProduct, smul_eq_mul, hΨ_raw_dual m m _ (Classical.choose_spec (Submodule.mkQ_surjective (QuadIdeal R 4) (b4 m)))]; simp
            · intro i _ hi; rw [smul_dotProduct, smul_eq_mul, hΨ_raw_dual m i _ (Classical.choose_spec (Submodule.mkQ_surjective (QuadIdeal R 4) (b4 i))),
                ite_eq_right_iff.mpr (fun e => absurd e.symm hi), mul_zero]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          rw [hsum]; exact (congr_fun (hML (φ.symm (Pi.single r 1)) qt) m).symm
        have hPhi_raw_t : ∀ l : Fin 3, (Φ_raw l).val t = α l := fun l => by
          have hdiff : Pi.single t 1 - ∑ i : Fin 3, α i • Classical.choose (Submodule.mkQ_surjective (QuadIdeal R 3) (b3 i)) ∈ QuadIdeal R 3 := by
            rw [← Submodule.Quotient.mk_eq_zero]
            change (QuadIdeal R 3).mkQ (Pi.single t 1 - ∑ i : Fin 3, α i • Classical.choose (Submodule.mkQ_surjective (QuadIdeal R 3) (b3 i))) = 0
            rw [map_sub, map_sum]; change qt - _ = 0
            have hrhs : ∑ i : Fin 3, (QuadIdeal R 3).mkQ (α i • Classical.choose (Submodule.mkQ_surjective (QuadIdeal R 3) (b3 i))) = qt :=
              (Finset.sum_congr rfl fun i _ => by
                rw [map_smul, Classical.choose_spec (Submodule.mkQ_surjective (QuadIdeal R 3) (b3 i))]).trans hqt_rep.symm
            rw [hrhs, sub_self]
          have h0 := dotProduct_eq_zero_of_mem_quadIdeal h hdiff (Φ_raw l).2
          rw [sub_dotProduct, sum_dotProduct, sub_eq_zero] at h0
          have hl : Pi.single t (1 : ℂ) ⬝ᵥ (Φ_raw l).val = (Φ_raw l).val t := by simp [dotProduct, Pi.single_apply]
          rw [← hl, h0, Finset.sum_eq_single l]
          · rw [smul_dotProduct, smul_eq_mul, hΦ_raw_dual l l _ (Classical.choose_spec (Submodule.mkQ_surjective (QuadIdeal R 3) (b3 l)))]; simp
          · intro i _ hi; rw [smul_dotProduct, smul_eq_mul, hΦ_raw_dual l i _ (Classical.choose_spec (Submodule.mkQ_surjective (QuadIdeal R 3) (b3 i))),
              ite_eq_right_iff.mpr (fun e => absurd e.symm hi), mul_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hlhs2 : mulLQ (φ.symm (Pi.single r 1)) (Pi.single t 1) ⬝ᵥ (Ψ k).val = ((P * ML (φ.symm (Pi.single r 1))) *ᵥ α) k := by
          simp only [Ψ, Submodule.coe_sum, Submodule.coe_smul_of_tower, dotProduct_sum, dotProduct_smul, smul_eq_mul, hdot_Psi_raw]
          rw [← Matrix.mulVec_mulVec]; rfl
        have hrhs2 : ∑ j : Fin 3, (skewMat3_r4 (Pi.single r 1)) k j * (Φ j).val t = ((skewMat3_r4 (Pi.single r 1) * Q⁻¹) *ᵥ α) k := by
          simp only [Φ, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hPhi_raw_t]
          rw [← Matrix.mulVec_mulVec]; rfl
        have hskew_eq : skewMat3_r4 (Pi.single r 1) * Q⁻¹ = P * ML (φ.symm (Pi.single r 1)) := by
          have h1 := hφ_eq (φ.symm (Pi.single r 1))
          rw [show φLin (φ.symm (Pi.single r 1)) = Pi.single r 1 from φ.apply_symm_apply _] at h1
          rw [← h1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ, Matrix.mul_one]
        rw [hlhs2, hrhs2, hskew_eq]
      let Vmat (b c : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun j d => (Φ j).val ![d, b, c]
      let V : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) := Submodule.span ℂ {B | ∃ b c : Fin 3, B = Vmat b c}
      let A0 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun r a => (φ.symm (Pi.single r 1)) a
      have hkey_mat : ∀ (k b c : Fin 3),
          skewMat3_r4 (Pi.single k 1) * Vmat b c = -(A0 * Matrix.of fun a d => (Ψ k).val ![a, d, b, c]) := by
        intro k b c; ext r d
        have h1 := hPsi_eq r k ![d, b, c]
        have hcons : ∀ a : Fin 3, Fin.cons (α := fun _ => Fin 3) a ![d, b, c] = ![a, d, b, c] := fun a => by funext i; fin_cases i <;> rfl
        simp_rw [hcons] at h1
        have hanti : ∀ j : Fin 3, (skewMat3_r4 (Pi.single k 1)) r j = -(skewMat3_r4 (Pi.single r 1)) k j := fun j => by
          fin_cases k <;> fin_cases r <;> fin_cases j <;> simp [skewMat3_r4]
        simp only [Matrix.mul_apply, Matrix.neg_apply, A0, Vmat, Matrix.of_apply, hanti, neg_mul, Finset.sum_neg_distrib]
        rw [← h1]
      let toMat : TwoQudit 3 →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
        { toFun := fun M => A0 * Matrix.of fun a d => M (a, d)
          map_add' := fun M₁ M₂ => by change A0 * ((Matrix.of fun a d => M₁ (a, d)) + (Matrix.of fun a d => M₂ (a, d))) = _; rw [Matrix.mul_add]
          map_smul' := fun α M => by change A0 * (α • Matrix.of fun a d => M (a, d)) = _; rw [Matrix.mul_smul]; rfl }
      have hso3V_le : Submodule.span ℂ {M : Matrix (Fin 3) (Fin 3) ℂ | ∃ x : Qudit 3, ∃ B ∈ V, M = skewMat3_r4 x * B} ≤
          (opKerQ h).map toMat := by
        rw [Submodule.span_le]; rintro _ ⟨x, B, hB, rfl⟩
        have hstep_k : ∀ k : Fin 3, skewMat3_r4 (Pi.single k 1) * B ∈ (opKerQ h).map toMat := fun k => by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hB
          · rintro _ ⟨b, c, rfl⟩; rw [hkey_mat k b c]
            have hslice_mem : (fun p : Fin 3 × Fin 3 => (Ψ k).val ![p.1, p.2, b, c]) ∈ opKerQ h := by
              have hsat := (applyTwoSiteQ_eq_zero_iff h (by decide : (0 : Fin 4) ≠ ⟨1, by decide⟩) (Ψ k).val).mp ((Ψ k).2 0 (by decide)) ![b, b, b, c]
              convert hsat using 1; ext ⟨a, d⟩; simp only [sliceQ]
              have hset : setTwoQ ![b, b, b, c] 0 ⟨1, by decide⟩ a d = ![a, d, b, c] := by funext i; fin_cases i <;> simp [setTwoQ]
              rw [hset]
            refine ⟨-(fun p : Fin 3 × Fin 3 => (Ψ k).val ![p.1, p.2, b, c]), (opKerQ h).neg_mem hslice_mem, by rw [map_neg]; rfl⟩
          · rw [Matrix.mul_zero]; exact Submodule.zero_mem _
          · intro _ _ _ _ h1 h2; rw [Matrix.mul_add]; exact Submodule.add_mem _ h1 h2
          · intro α _ _ h1; rw [Matrix.mul_smul]; exact Submodule.smul_mem _ α h1
        have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 + x 2 • Pi.single 2 1 := by ext i; fin_cases i <;> simp
        rw [hx, skewMat3_r4_add, skewMat3_r4_add, skewMat3_r4_smul, skewMat3_r4_smul, skewMat3_r4_smul,
          Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hstep_k 0)) (Submodule.smul_mem _ _ (hstep_k 1))) (Submodule.smul_mem _ _ (hstep_k 2))
      have hso3V_dim : Module.finrank ℂ
          (Submodule.span ℂ {M : Matrix (Fin 3) (Fin 3) ℂ | ∃ x : Qudit 3, ∃ B ∈ V, M = skewMat3_r4 x * B}) ≤ 5 :=
        (Submodule.finrank_mono hso3V_le).trans ((Submodule.finrank_map_le _ _).trans hdimK.le)
      have hΦ_li : LinearIndependent ℂ Φ := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        have hsum : ∑ l : Fin 3, (∑ j : Fin 3, g j * Q⁻¹ j l) • Φ_raw l = 0 := by
          rw [← hg]; simp only [Φ, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => by rw [Finset.sum_smul]
        have hzero := Fintype.linearIndependent_iff.mp hΦ_raw_li _ hsum
        have hmul : (Q⁻¹)ᵀ *ᵥ g = 0 := by ext l; simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using hzero l
        have h2 := congr_arg (Qᵀ *ᵥ ·) hmul
        rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hQ,
          Matrix.transpose_one, Matrix.one_mulVec] at h2
        intro j; exact congr_fun h2 j
      let bΦ : Module.Basis (Fin 3) ℂ (GroundSpace1DOpenQ h 3) := basisOfLinearIndependentOfCardEqFinrank hΦ_li (by simp [hdim3])
      have hdimV : 3 ≤ Module.finrank ℂ V := by
        let bV := Module.finBasis ℂ V
        let coeff (i : Fin (Module.finrank ℂ V)) : TwoQudit 3 :=
          fun p => bV.repr ⟨Vmat p.1 p.2, Submodule.subset_span ⟨p.1, p.2, rfl⟩⟩ i
        have hle : sliceSpanR3 h ≤ Submodule.span ℂ (Set.range coeff) := by
          rw [sliceSpanR3, Submodule.span_le]; rintro _ ⟨Θ, hΘ, d, rfl⟩
          have hrepΘ := (bΦ.sum_repr ⟨Θ, hΘ⟩).symm
          have hslice : (fun p : Fin 3 × Fin 3 => Θ ![d, p.1, p.2]) =
              ∑ i : Fin (Module.finrank ℂ V), (∑ j : Fin 3, bΦ.repr ⟨Θ, hΘ⟩ j * (bV i).val j d) • coeff i := by
            ext ⟨b, c⟩; have h1 := congr_fun (congr_arg Subtype.val hrepΘ) ![d, b, c]
            have hrepV := (bV.sum_repr ⟨Vmat b c, Submodule.subset_span ⟨b, c, rfl⟩⟩).symm
            have hV_jd : ∀ j : Fin 3, (Φ j).val ![d, b, c] = ∑ i : Fin (Module.finrank ℂ V), coeff i (b, c) * (bV i).val j d := fun j => by
              have h1V := congr_fun (congr_fun (congr_arg Subtype.val hrepV) j) d
              simp only [Vmat, Matrix.of_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower,
                Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h1V
              exact h1V
            simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, bΦ, coe_basisOfLinearIndependentOfCardEqFinrank] at h1 ⊢
            rw [h1]; simp_rw [hV_jd, Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [hslice]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        have hdim_span : Module.finrank ℂ (Submodule.span ℂ (Set.range coeff)) ≤ Module.finrank ℂ V := by
          have hcard : (Set.range coeff).toFinset.card ≤ Module.finrank ℂ V := by
            rw [Set.toFinset_range]
            exact Finset.card_image_le.trans (by simp)
          exact (finrank_span_le_card (Set.range coeff)).trans hcard
        have h12 : Module.finrank ℂ (sliceSpanR3 h) ≤ Module.finrank ℂ V :=
          (Submodule.finrank_mono hle).trans hdim_span
        exact le_trans (by omega) h12
      have hno_left : ∀ u : Qudit 3, (∀ B ∈ V, Bᵀ *ᵥ u = 0) → u = 0 := by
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
      -- Apply our new `so3_mul_subspace_dim_le_five_classify`: `V` has a common right kernel `r₀ ≠ 0`!
      obtain ⟨r₀, hr₀_ne, hr₀_V⟩ := so3_mul_subspace_dim_le_five_classify V hdimV hno_left hso3V_dim
      -- Therefore EVERY `Θ ∈ G_3(h)` has site-0 fibers in the 2-dim qubit subspace `S₂ := r₀^⊥`!
      let evR0 : Qudit 3 →ₗ[ℂ] ℂ :=
        { toFun := fun v => v ⬝ᵥ r₀, map_add' := fun _ _ => add_dotProduct _ _ _, map_smul' := fun _ _ => smul_dotProduct _ _ _ }
      let S₂ : Submodule ℂ (Qudit 3) := LinearMap.ker evR0
      have hS₂_dim : Module.finrank ℂ S₂ = 2 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker evR0
        have hpos : 0 < Module.finrank ℂ (LinearMap.range evR0) := by
          have hex : ∃ a : Fin 3, r₀ a ≠ 0 := by by_contra hall; push Not at hall; exact hr₀_ne (funext hall)
          rcases hex with ⟨a, ha⟩; rw [Module.finrank_pos_iff]
          exact ⟨⟨⟨evR0 (Pi.single a 1), Pi.single a 1, rfl⟩, 0, fun e => ha (by
            have h1 := congr_arg Subtype.val e
            simp [evR0, dotProduct, Pi.single_apply] at h1; exact h1)⟩⟩
        have hle1 : Module.finrank ℂ (LinearMap.range evR0) ≤ 1 := (Submodule.finrank_le _).trans (by simp)
        have h3 : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
        change Module.finrank ℂ (LinearMap.ker evR0) = 2; omega
      have hG3_in_S₂ : ∀ Θ ∈ GroundSpace1DOpenQ h 3, ∀ b c : Fin 3, (fun a : Fin 3 => Θ ![a, b, c]) ∈ S₂ := fun Θ hΘ b c => by
        have hrepΘ := (bΦ.sum_repr ⟨Θ, hΘ⟩).symm
        change (fun a : Fin 3 => Θ ![a, b, c]) ⬝ᵥ r₀ = 0
        have hcalc : (fun a : Fin 3 => Θ ![a, b, c]) ⬝ᵥ r₀ =
            ∑ j : Fin 3, bΦ.repr ⟨Θ, hΘ⟩ j * ((Vmat b c *ᵥ r₀) j) := by
          simp only [dotProduct, Matrix.mulVec, Vmat, Matrix.of_apply, Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
          have h1 := congr_fun (congr_arg Subtype.val hrepΘ) ![a, b, c]
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, bΦ, coe_basisOfLinearIndependentOfCardEqFinrank] at h1
          rw [h1, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hcalc, hr₀_V (Vmat b c) (Submodule.subset_span ⟨b, c, rfl⟩)]; simp
      -- Restrict a nonzero `Ω ∈ G_6(h)` to its first 4 sites → nonzero 4-site ground state in `K_S₂ := opKerQ h ⊓ tensorSubspace S₂ S₂`!
      let K_S₂ : Submodule ℂ (TwoQudit 3) := opKerQ h ⊓ tensorSubspace S₂ S₂
      by_cases hKS2_ge3 : 3 ≤ Module.finrank ℂ K_S₂
      · exact (qubit_subspace_dimK_ge_three_imp_prodState h S₂ hS₂_dim hKS2_ge3).2
      · rcases h6 with ⟨Ω, hΩ_ne, hΩ_sat⟩
        have hex_s : ∃ s₀ : Fin 6 → Fin 3, Ω s₀ ≠ 0 := by by_contra hall; push Not at hall; exact hΩ_ne (funext hall)
        rcases hex_s with ⟨s₀, hs₀⟩
        let φ4 : QState 3 (Fin 4) := fun t => Ω ![t 0, t 1, t 2, t 3, s₀ 4, s₀ 5]
        have hφ4_ne : φ4 ≠ 0 := fun h0 => hs₀ (by
          have h1 := congr_fun h0 ![s₀ 0, s₀ 1, s₀ 2, s₀ 3]
          have heq : ![s₀ 0, s₀ 1, s₀ 2, s₀ 3, s₀ 4, s₀ 5] = s₀ := by funext k; fin_cases k <;> rfl
          simpa [φ4, heq] using h1)
        have hφ4_ff : IsFF1DOpenQ (opOfSubspace K_S₂) 4 := by
          refine ⟨φ4, hφ4_ne, fun i hi => ?_⟩
          have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
          rw [applyTwoSiteQ_eq_zero_iff (opOfSubspace K_S₂) hne, opKerQ_opOfSubspace]
          intro t
          let extT : Fin 6 → Fin 3 := ![t 0, t 1, t 2, t 3, s₀ 4, s₀ 5]
          refine ⟨?_, ?_⟩
          · -- Bond `(i, i+1)` of `φ4` is bond `(i, i+1)` of `Ω`, hence in `opKerQ h`!
            have hΩ_4 : φ4 ∈ GroundSpace1DOpenQ h 4 := by
              have hw := window_mem_groundSpace1DOpenQ (off := 0) (len := 4) (by decide : 0 + 4 ≤ 6) hΩ_sat s₀
              convert hw using 1; ext u; apply congr_arg Ω; funext k; fin_cases k <;> simp
            exact (applyTwoSiteQ_eq_zero_iff h hne φ4).mp (hΩ_4 i hi) t
          · -- Both fibers of `sliceQ φ4 i (i+1) t` lie in `S₂` via 3-site windows of `Ω` starting at `i` and `i + 1`!
            change sliceQ φ4 i ⟨i.val + 1, hi⟩ t ∈ tensorSubspace S₂ S₂
            rw [mem_tensorSubspace_iff_slices]; constructor
            · intro b
              let bg1 : Fin 6 → Fin 3 := Function.update extT ⟨i.val + 1, by omega⟩ b
              have hwin := window_mem_groundSpace1DOpenQ (off := i.val) (len := 3) (by omega : i.val + 3 ≤ 6) hΩ_sat bg1
              have hm := hG3_in_S₂ _ hwin b (bg1 ⟨i.val + 2, by omega⟩)
              convert hm using 1; ext a; simp only [sliceQ, φ4]; apply congr_arg Ω; funext k
              simp only [setTwoQ, bg1, extT, Function.update_apply]
              fin_cases i <;> fin_cases k <;> simp at hi ⊢
            · intro a
              let bg2 : Fin 6 → Fin 3 := Function.update extT ⟨i.val, by omega⟩ a
              have hwin := window_mem_groundSpace1DOpenQ (off := i.val + 1) (len := 3) (by omega : (i.val + 1) + 3 ≤ 6) hΩ_sat bg2
              have hm := hG3_in_S₂ _ hwin (bg2 ⟨i.val + 2, by omega⟩) (bg2 ⟨i.val + 3, by omega⟩)
              convert hm using 1; ext b; simp only [sliceQ, φ4]; apply congr_arg Ω; funext k
              simp only [setTwoQ, bg2, extT, Function.update_apply]
              fin_cases i <;> fin_cases k <;> simp at hi ⊢
        have hall := cutoff_1d_open_dimK_le_two (opOfSubspace K_S₂) (by rw [opKerQ_opOfSubspace]; omega) hφ4_ff
        intro L
        exact isFF1DOpenQ_of_opKerQ_le (by rw [opKerQ_opOfSubspace]; exact inf_le_left) (hall L)
  · -- Degenerate case (`¬ Injective φLin`): reduces to rank-free `qutrit_g3_three_comp_ff`!
    have hdim_rng : Module.finrank ℂ (LinearMap.range φLin) ≤ 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker φLin
      have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker φLin) := by
        rw [Module.finrank_pos_iff]
        have hne : LinearMap.ker φLin ≠ ⊥ := fun hb => hφ_inj (LinearMap.ker_eq_bot.mp hb)
        obtain ⟨z, hz, hzne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        exact ⟨⟨⟨z, hz⟩, 0, fun e => hzne (congr_arg Subtype.val e)⟩⟩
      have h3 : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
      rw [h3] at hrn; omega
    have hex_H2 : ∃ H2 : Submodule ℂ (Qudit 3), LinearMap.range φLin ≤ H2 ∧ Module.finrank ℂ H2 = 2 := by
      by_cases h2 : Module.finrank ℂ (LinearMap.range φLin) = 2
      · exact ⟨LinearMap.range φLin, le_rfl, h2⟩
      · obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range φLin)
        have hsum := Submodule.finrank_add_eq_of_isCompl hC
        have h3 : Module.finrank ℂ (Qudit 3) = 3 := by simp [Qudit]
        let k := 2 - Module.finrank ℂ (LinearMap.range φLin); let bC := Module.finBasis ℂ C
        let T : Submodule ℂ (Qudit 3) := Submodule.span ℂ (Set.range fun j : Fin k => (bC ⟨j.val, by omega⟩ : Qudit 3))
        have hT_le : T ≤ C := Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (bC ⟨j.val, by omega⟩).2)
        have hT_dim : Module.finrank ℂ T = k := by
          have hli : LinearIndependent ℂ (fun j : Fin k => (bC ⟨j.val, by omega⟩ : Qudit 3)) :=
            (bC.linearIndependent.comp (fun j : Fin k => (⟨j.val, by omega⟩ : Fin _))
              (fun _ _ e => Fin.ext (by simpa using congr_arg Fin.val e))).map' C.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
          rw [finrank_span_eq_card hli, Fintype.card_fin]
        refine ⟨LinearMap.range φLin ⊔ T, le_sup_left, ?_⟩
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range φLin) T
        have hinf : LinearMap.range φLin ⊓ T = ⊥ := by rw [eq_bot_iff]; exact (inf_le_inf_left _ hT_le).trans hC.disjoint.le_bot
        rw [hinf, finrank_bot, add_zero, hT_dim] at hsup; omega
    rcases hex_H2 with ⟨H2, hH2_ge, hH2_dim⟩
    let bH2 : Module.Basis (Fin 2) ℂ H2 := Module.finBasisOfFinrankEq ℂ H2 hH2_dim
    let w_vec : Qudit 3 := cross3_r4 (bH2 0).val (bH2 1).val
    let toA3 : Qudit 3 ≃ₗ[ℂ] QuadAlg R 3 := (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 3)).symm.trans b3.repr.symm
    let Qlin : Qudit 3 ≃ₗ[ℂ] Qudit 3 :=
      { toFun := fun v => Q *ᵥ v, invFun := fun v => Q⁻¹ *ᵥ v,
        left_inv := fun v => by dsimp only; rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQ, Matrix.one_mulVec],
        right_inv := fun v => by dsimp only; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQ, Matrix.one_mulVec],
        map_add' := fun _ _ => Matrix.mulVec_add _ _ _, map_smul' := fun _ _ => Matrix.mulVec_smul _ _ _ }
    let U : Submodule ℂ (QuadAlg R 3) := (H2.map Qlin.toLinearMap).map toA3.toLinearMap
    have hU_dim : Module.finrank ℂ U = 2 := by rw [LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq, hH2_dim]
    let w : QuadAlg R 4 := b4.repr.symm (Finsupp.equivFunOnFinite.symm (P⁻¹ *ᵥ w_vec))
    refine qutrit_g3_three_comp_ff h hdim3 hdim4 U hU_dim w fun z u hu => ?_
    rcases hu with ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hx : φLin z ∈ H2 := hH2_ge ⟨z, rfl⟩
    have hrx := (bH2.sum_repr ⟨φLin z, hx⟩).symm; rw [Fin.sum_univ_two] at hrx
    have hry := (bH2.sum_repr ⟨y, hy⟩).symm; rw [Fin.sum_univ_two] at hry
    let ax0 := bH2.repr ⟨φLin z, hx⟩ 0; let ax1 := bH2.repr ⟨φLin z, hx⟩ 1
    let ay0 := bH2.repr ⟨y, hy⟩ 0; let ay1 := bH2.repr ⟨y, hy⟩ 1
    have hcross : cross3_r4 (φLin z) y = (ax0 * ay1 - ax1 * ay0) • w_vec := by
      have h1 : φLin z = ax0 • (bH2 0).val + ax1 • (bH2 1).val := by simpa [ax0, ax1] using congr_arg Subtype.val hrx
      have h2 : y = ay0 • (bH2 0).val + ay1 • (bH2 1).val := by simpa [ay0, ay1] using congr_arg Subtype.val hry
      rw [h1, h2]; ext i; fin_cases i <;> simp [cross3_r4, w_vec] <;> ring
    rw [Submodule.mem_span_singleton]; refine ⟨ax0 * ay1 - ax1 * ay0, ?_⟩
    apply b4.repr.injective; ext i
    have h1 := hML z (toA3 (Qlin y))
    have hcoord : (fun j => b3.repr (toA3 (Qlin y)) j) = Q *ᵥ y := by ext j; simp [toA3, Qlin]
    rw [hcoord] at h1
    have h2 : P *ᵥ (ML z *ᵥ (Q *ᵥ y)) = cross3_r4 (φLin z) y := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hφ_eq z, skewMat3_r4_mulVec]
    have h3 := congr_arg (P⁻¹ *ᵥ ·) h2
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP, Matrix.one_mulVec, hcross, Matrix.mulVec_smul] at h3
    simpa [w, map_smul] using (congr_fun (h1.symm.trans h3) i).symm

/-- Helper: left-side dichotomy at `(dim K = 5, g_3 = 3, g_4 = 3, IsFF1DOpenQ h 6)`. -/
private lemma algMulL3_dichotomy_or_ff_r4 (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 5)
    (hdim3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 3)
    (hdim4 : Module.finrank ℂ (GroundSpace1DOpenQ h 4) = 3)
    (h6 : IsFF1DOpenQ h 6) :
    (∀ L : ℕ, IsFF1DOpenQ h L) ∨
    (∃ W_L : Submodule ℂ (QState 3 (Fin 3)), W_L ≤ GroundSpace1DOpenQ h 3 ∧
      Module.finrank ℂ W_L ≤ 2 ∧
      ∀ Ψ ∈ GroundSpace1DOpenQ h 4, ∀ a : Fin 3, (fun t : Fin 3 → Fin 3 => Ψ (Fin.cons a t)) ∈ W_L) := by
  classical
  let R := rowSpaceQ h
  have hdimA3 : Module.finrank ℂ (QuadAlg R 3) = 3 := by rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]; exact hdim3
  have hdimA4 : Module.finrank ℂ (QuadAlg R 4) = 3 := by rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]; exact hdim4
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
    intro z u; ext i; have hu := (b3.sum_repr u).symm
    conv_rhs => rw [hu, map_sum, map_sum]
    have hfs : (∑ j : Fin 3, b4.repr (algMulL R 3 z (b3.repr u j • b3 j))) i =
        ∑ j : Fin 3, (b4.repr (algMulL R 3 z (b3.repr u j • b3 j))) i := by simp
    rw [hfs]; simp only [ML, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, Matrix.of_apply,
      map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  by_cases hreg : ∃ z : Qudit 3, (ML z).det ≠ 0
  · -- Injective `algMulL 3 z` → CLOSED IMMEDIATELY by our 4-line Universal Surjective-Contraction Collapse!
    left; rcases hreg with ⟨z, hz⟩
    refine cutoff_1d_open_g3_three_of_inj h hdim3.le (Or.inl ⟨z, ?_⟩) h6
    have hunit : IsUnit (ML z).det := isUnit_iff_ne_zero.mpr hz
    rw [injective_iff_map_eq_zero]; intro u hu
    have h1 := hML z u; rw [hu, map_zero] at h1
    have h2 := congr_arg ((ML z)⁻¹ *ᵥ ·) h1
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec] at h2
    have hz0 : (fun i : Fin 3 => (0 : Fin 3 →₀ ℂ) i) = 0 := rfl
    rw [hz0, Matrix.mulVec_zero] at h2
    apply b3.repr.injective; ext j; simpa [map_zero] using congr_fun h2 j
  · push Not at hreg
    have hno_left : ∀ u : Qudit 3, (∀ z : Qudit 3, (ML z)ᵀ *ᵥ u = 0) → u = 0 := by
      intro u hu
      let φ : QuadAlg R 4 →ₗ[ℂ] ℂ :=
        { toFun := fun q => ∑ i : Fin 3, u i * b4.repr q i
          map_add' := fun _ _ => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun α _ => by simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring }
      have hφ_range : ∀ (a : Fin 3) (q : QuadAlg R 3), φ (algMulL R 3 (Pi.single a 1) q) = 0 := by
        intro a q; have h1 := hML (Pi.single a 1) q
        have h2 : ∑ i : Fin 3, u i * (ML (Pi.single a 1) *ᵥ fun j => b3.repr q j) i = 0 := by
          have heq : ∑ i : Fin 3, u i * (ML (Pi.single a 1) *ᵥ fun j => b3.repr q j) i =
              ∑ j : Fin 3, ((ML (Pi.single a 1))ᵀ *ᵥ u) j * b3.repr q j := by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          rw [heq, hu (Pi.single a 1)]; simp
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        exact (Finset.sum_congr rfl fun i _ => by rw [← congr_fun h1 i]).trans h2
      have hφ_all : ∀ q : QuadAlg R 4, φ q = 0 := fun q => by
        have hmem : q ∈ ⨆ a : Fin 3, LinearMap.range (algMulL R 3 (Pi.single a 1)) := by rw [algMulL_iSup_range_eq_top]; trivial
        have hle : (⨆ a : Fin 3, LinearMap.range (algMulL R 3 (Pi.single a 1))) ≤ LinearMap.ker φ :=
          iSup_le fun a => by rintro _ ⟨q', rfl⟩; exact hφ_range a q'
        exact hle hmem
      ext i; simpa [φ, Module.Basis.repr_self, Finsupp.single_apply] using hφ_all (b4 i)
    by_cases hck : ∃ v : Qudit 3, v ≠ 0 ∧ ∀ z : Qudit 3, ML z *ᵥ v = 0
    · right; rcases hck with ⟨v, hv_ne, hv0⟩
      let u₀ : QuadAlg R 3 := ∑ j : Fin 3, v j • b3 j
      have hu₀_ne : u₀ ≠ 0 := fun h0 => hv_ne (funext (Fintype.linearIndependent_iff.mp b3.linearIndependent v h0))
      have hu₀_kill : ∀ z : Qudit 3, algMulL R 3 z u₀ = 0 := fun z => by
        apply b4.repr.injective; ext i; have h1 := hML z u₀
        have hcoord : (fun j => b3.repr u₀ j) = v := by ext j; simp [u₀, map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply]
        rw [hcoord, hv0 z] at h1; simpa using (congr_fun h1 i).symm
      obtain ⟨rep₀, hrep₀⟩ := Submodule.mkQ_surjective (QuadIdeal R 3) u₀
      have hrep₀_nmem : rep₀ ∉ QuadIdeal R 3 := fun hm => hu₀_ne (by rw [← hrep₀]; exact (Submodule.Quotient.mk_eq_zero _).mpr hm)
      let evalR : GroundSpace1DOpenQ h 3 →ₗ[ℂ] ℂ :=
        { toFun := fun Φ => rep₀ ⬝ᵥ Φ.val, map_add' := fun _ _ => by simp [dotProduct_add],
          map_smul' := fun _ _ => by simp [dotProduct_smul] }
      have heval_ne : evalR ≠ 0 := by
        obtain ⟨Φ, hΦ, hdot⟩ := exists_groundState_dot_ne_zero h hrep₀_nmem
        intro h0; exact hdot (congr_arg (fun g : GroundSpace1DOpenQ h 3 →ₗ[ℂ] ℂ => g ⟨Φ, hΦ⟩) h0)
      let W_L : Submodule ℂ (QState 3 (Fin 3)) := (LinearMap.ker evalR).map (GroundSpace1DOpenQ h 3).subtype
      refine ⟨W_L, by rintro _ ⟨Φ, _, rfl⟩; exact Φ.2, ?_, fun Ψ hΨ a => ?_⟩
      · rw [← (Submodule.equivMapOfInjective (GroundSpace1DOpenQ h 3).subtype Subtype.val_injective _).finrank_eq]
        have hrn := LinearMap.finrank_range_add_finrank_ker evalR; rw [hdim3] at hrn
        have hr_pos : 0 < Module.finrank ℂ (LinearMap.range evalR) := by
          rw [Module.finrank_pos_iff]
          have hex : ∃ Φ, evalR Φ ≠ 0 := by by_contra hall; push Not at hall; exact heval_ne (LinearMap.ext hall)
          rcases hex with ⟨Φ, hΦ⟩; exact ⟨⟨⟨evalR Φ, Φ, rfl⟩, 0, fun e => hΦ (congr_arg Subtype.val e)⟩⟩
        omega
      · refine ⟨⟨fun t => Ψ (Fin.cons a t), cons_mem_groundSpace1DOpenQ hΨ a⟩, ?_, rfl⟩
        change rep₀ ⬝ᵥ (fun t => Ψ (Fin.cons a t)) = 0
        have hmul_ideal : mulLQ (Pi.single a 1) rep₀ ∈ QuadIdeal R 4 := by
          rw [← Submodule.Quotient.mk_eq_zero]; change algMulL R 3 (Pi.single a 1) ((QuadIdeal R 3).mkQ rep₀) = 0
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
    · left; push Not at hck
      have hno_right : ∀ v : Qudit 3, (∀ z : Qudit 3, ML z *ᵥ v = 0) → v = 0 := fun v hv => by
        by_contra hv_ne; rcases hck v hv_ne with ⟨z, hz⟩; exact hz (hv z)
      rcases singular_mat3_space_classification ML hreg hno_right hno_left with
          ⟨U_v, hdimUv, w_v, hcomp⟩ | ⟨P, Q, hP, hQ, hskew⟩
      · let toA3 : Qudit 3 ≃ₗ[ℂ] QuadAlg R 3 := (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 3)).symm.trans b3.repr.symm
        let U : Submodule ℂ (QuadAlg R 3) := U_v.map toA3.toLinearMap
        have hdimU : Module.finrank ℂ U = 2 := by rw [LinearEquiv.finrank_map_eq, hdimUv]
        let w : QuadAlg R 4 := b4.repr.symm (Finsupp.equivFunOnFinite.symm w_v)
        refine qutrit_g3_three_comp_ff h hdim3 hdim4 U hdimU w fun z u hu => ?_
        rcases hu with ⟨v, hv, rfl⟩
        have hm := hcomp z v hv; rw [Submodule.mem_span_singleton] at hm; rcases hm with ⟨α, hα⟩
        rw [Submodule.mem_span_singleton]; refine ⟨α, ?_⟩
        apply b4.repr.injective; ext i
        have h1 := hML z (toA3 v); have hcoord : (fun j => b3.repr (toA3 v) j) = v := by ext j; simp [toA3]
        rw [hcoord] at h1; simpa [w, map_smul] using (congr_fun (h1.symm.trans hα.symm) i).symm
      · exact qutrit_dimK_five_g3_three_so3_ff h hdimK hdim3 hdim4 h6 b3 b4 ML hML P Q hP hQ hskew

/-- Reversal preserves `GroundSpace1DOpenQ` and `opKerQ` dimensions. -/
private lemma rev_mem_gs_r4 {d n : ℕ} {h : TwoQuditOp d}
    {Φ : QState d (Fin n)} (hΦ : Φ ∈ GroundSpace1DOpenQ h n) :
    (fun s : Fin n → Fin d => Φ (fun i => s i.rev)) ∈ GroundSpace1DOpenQ (revOp h) n := by
  intro i hi
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  rw [applyTwoSiteQ_eq_zero_iff (revOp h) hne]; intro t; rw [mem_opKerQ_revOp_iff]
  let j : Fin n := ⟨n - 2 - i.val, by omega⟩
  have hj : j.val + 1 < n := by dsimp [j]; omega
  have hnej : j ≠ ⟨j.val + 1, hj⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  have hsat := (applyTwoSiteQ_eq_zero_iff h hnej Φ).mp (hΦ j hj) (fun k => t k.rev)
  convert hsat using 1; ext ⟨a, b⟩; simp only [sliceQ]; congr 1; funext k; simp only [setTwoQ]
  have hrev_j : j.rev = ⟨i.val + 1, hi⟩ := Fin.ext (by simp [Fin.rev, j]; omega)
  have hrev_j1 : (⟨j.val + 1, hj⟩ : Fin n).rev = i := Fin.ext (by simp [Fin.rev, j]; omega)
  by_cases hkj : k = j
  · subst hkj; rw [hrev_j]; simp [hne.symm]
  · by_cases hkj1 : k = ⟨j.val + 1, hj⟩
    · subst hkj1; rw [hrev_j1]; simp [hkj]
    · have hk1 : k.rev ≠ i := fun e => hkj1 (by rw [← Fin.rev_rev k, e, ← hrev_j1, Fin.rev_rev])
      have hk2 : k.rev ≠ ⟨i.val + 1, hi⟩ := fun e => hkj (by rw [← Fin.rev_rev k, e, ← hrev_j, Fin.rev_rev])
      simp [hkj, hkj1, hk1, hk2]

private lemma finrank_gs_revOp_r4 {d : ℕ} (h : TwoQuditOp d) (n : ℕ) :
    Module.finrank ℂ (GroundSpace1DOpenQ (revOp h) n) = Module.finrank ℂ (GroundSpace1DOpenQ h n) := by
  have hrr : revOp (revOp h) = h := by ext ⟨a, b⟩ ⟨c, e⟩; simp [revOp]
  let eG : GroundSpace1DOpenQ h n ≃ₗ[ℂ] GroundSpace1DOpenQ (revOp h) n :=
    { toFun := fun Φ => ⟨fun s => Φ.val (fun i => s i.rev), rev_mem_gs_r4 Φ.2⟩
      invFun := fun Φ => ⟨fun s => Φ.val (fun i => s i.rev), by have h1 := rev_mem_gs_r4 Φ.2; rwa [hrr] at h1⟩
      left_inv := fun _ => by apply Subtype.ext; ext s; simp
      right_inv := fun _ => by apply Subtype.ext; ext s; simp
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact eG.symm.finrank_eq

private lemma finrank_opKerQ_revOp_r4 {d : ℕ} (h : TwoQuditOp d) :
    Module.finrank ℂ (opKerQ (revOp h)) = Module.finrank ℂ (opKerQ h) := by
  let eK : opKerQ h ≃ₗ[ℂ] opKerQ (revOp h) :=
    { toFun := fun M => ⟨fun p => M.val (p.2, p.1), (mem_opKerQ_revOp_iff h _).mpr M.2⟩
      invFun := fun M => ⟨fun p => M.val (p.2, p.1), (mem_opKerQ_revOp_iff h _).mp M.2⟩
      left_inv := fun _ => Subtype.ext rfl, right_inv := fun _ => Subtype.ext rfl
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact eK.symm.finrank_eq

/-- **Theorem B-H2 (Upper Bound — Exact Qutrit Rank-4 `g_3 = 3` 1D Open Cutoff `= 6`)**:
    For EVERY general (non-reflection-symmetric, non-PSD) two-qutrit interaction `h : TwoQuditOp 3`
    with `dim opKerQ h = 5` (`rank h = 4`) and `dim G_3(h) = 3`,
    1D open frustration-freeness at `L = 6` unconditionally implies 1D open frustration-freeness
    for EVERY chain length `L : ℕ`! -/
theorem qutrit_dimK_five_g3_three_1d_open_cutoff_upper (h : TwoQuditOp 3)
    (hdimK : Module.finrank ℂ (opKerQ h) = 5)
    (hdim3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 3)
    (h6 : IsFF1DOpenQ h 6) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  by_cases h4le2 : Module.finrank ℂ (GroundSpace1DOpenQ h 4) ≤ 2
  · exact ff6_dim_le_two_branch_ff h h6 (Or.inr (Or.inl h4le2))
  · by_cases h4ge4 : 4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 4)
    · exact qutrit_dimK_five_g3_three_g4_ge_four_ff h hdimK hdim3 h4ge4 h6
    · have hdim4 : Module.finrank ℂ (GroundSpace1DOpenQ h 4) = 3 := by omega
      rcases algMulL3_dichotomy_or_ff_r4 h hdimK hdim3 hdim4 h6 with hdone | ⟨W_L, hWL_le, hWL_dim, hWL_mem⟩
      · exact hdone
      · have h6_rev : IsFF1DOpenQ (revOp h) 6 := (isFF1DOpenQ_revOp_iff h 6).mpr h6
        rcases algMulL3_dichotomy_or_ff_r4 (revOp h) (by rw [finrank_opKerQ_revOp_r4, hdimK])
            (by rw [finrank_gs_revOp_r4, hdim3]) (by rw [finrank_gs_revOp_r4, hdim4]) h6_rev with
            hdone_rev | ⟨W_L_rev, hWLr_le, hWLr_dim, hWLr_mem⟩
        · intro L; exact (isFF1DOpenQ_revOp_iff h L).mp (hdone_rev L)
        · have hrr : revOp (revOp h) = h := by ext ⟨a, b⟩ ⟨c, e⟩; simp [revOp]
          let rev3 : QState 3 (Fin 3) ≃ₗ[ℂ] QState 3 (Fin 3) :=
            { toFun := fun Φ s => Φ (fun i => s i.rev), invFun := fun Φ s => Φ (fun i => s i.rev),
              left_inv := fun _ => by ext s; simp, right_inv := fun _ => by ext s; simp,
              map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          let W_R : Submodule ℂ (QState 3 (Fin 3)) := W_L_rev.map rev3.toLinearMap
          have hWR_le : W_R ≤ GroundSpace1DOpenQ h 3 := by
            rintro _ ⟨Φ, hΦ, rfl⟩; have := rev_mem_gs_r4 (hWLr_le hΦ); rwa [hrr] at this
          have hWR_dim : Module.finrank ℂ W_R ≤ 2 := by rw [LinearEquiv.finrank_map_eq]; exact hWLr_dim
          have hWR_mem : ∀ Ψ ∈ GroundSpace1DOpenQ h 4, ∀ c : Fin 3, (fun t : Fin 3 → Fin 3 => Ψ (Fin.snoc t c)) ∈ W_R := by
            intro Ψ hΨ c
            refine ⟨fun t => (fun s : Fin 4 → Fin 3 => Ψ (fun i => s i.rev)) (Fin.cons c t), hWLr_mem _ (rev_mem_gs_r4 hΨ) c, ?_⟩
            ext t; change Ψ (fun i : Fin 4 => (Fin.cons (α := fun _ => Fin 3) c (fun j : Fin 3 => t j.rev)) i.rev) = Ψ (Fin.snoc t c)
            congr 1; funext k; fin_cases k <;> rfl
          exact (two_sided_dim2_intersection_imp_prodState (L := 3) (by decide) h hdim3 (by rw [hdim4])
            W_L W_R hWL_le hWR_le hWL_dim hWR_dim hWL_mem hWR_mem).2

/-! #### Explicit 8-Nonzero `{0, 1}` PSD Sharpness Witness for Theorem B-H2 (`rank = 4, g_3 = 3, L = 5` FF, `L = 6` Frustrated) -/

/-- The 4 binary `{0, 1}` relation vectors (8 total nonzeros) of `hQutritRank4G3Three`:
    - `r_0 = |00⟩ + |22⟩`
    - `r_1 = |01⟩`
    - `r_2 = |02⟩ + |12⟩ + |22⟩`
    - `r_3 = |11⟩ + |20⟩`. -/
def r4g3_rel : Fin 4 → TwoQudit 3 :=
  ![fun p => if p = (0, 0) ∨ p = (2, 2) then 1 else 0,
    fun p => if p = (0, 1) then 1 else 0,
    fun p => if p = (0, 2) ∨ p = (1, 2) ∨ p = (2, 2) then 1 else 0,
    fun p => if p = (1, 1) ∨ p = (2, 0) then 1 else 0]

/-- Explicit 8-nonzero `{0, 1}` PSD qutrit rank-4 interaction with `g_3 = 3` and exact 1D open
    frustration threshold `L = 6` (`H = [1, 3, 5, 3, 2, 1, 0]`). -/
def hQutritRank4G3Three : TwoQuditOp 3 :=
  sumRankOneOpQ r4g3_rel

theorem posSemidef_hQutritRank4G3Three : hQutritRank4G3Three.PosSemidef :=
  posSemidef_sumRankOneOpQ r4g3_rel

lemma mem_opKerQ_hQutritRank4G3Three_iff (M : TwoQudit 3) :
    M ∈ opKerQ hQutritRank4G3Three ↔
      M (0, 0) + M (2, 2) = 0 ∧
      M (0, 1) = 0 ∧
      M (0, 2) + M (1, 2) + M (2, 2) = 0 ∧
      M (1, 1) + M (2, 0) = 0 := by
  rw [hQutritRank4G3Three, mem_opKerQ_sumRankOneOpQ_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp [r4g3_rel, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three] at h0 h1 h2 h3
    exact ⟨by linear_combination h0, h1, by linear_combination h2, by linear_combination h3⟩
  · rintro ⟨h0, h1, h2, h3⟩ k
    fin_cases k <;> simp [r4g3_rel, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
    · linear_combination h0
    · exact h1
    · linear_combination h2
    · linear_combination h3

theorem finrank_opKerQ_hQutritRank4G3Three :
    Module.finrank ℂ (opKerQ hQutritRank4G3Three) = 5 := by
  let e : opKerQ hQutritRank4G3Three ≃ₗ[ℂ] (Fin 5 → ℂ) :=
    { toFun := fun M => ![M.val (1, 0), M.val (1, 2), M.val (2, 0), M.val (2, 1), M.val (2, 2)]
      invFun := fun v => ⟨fun p => match p with
        | (0, 0) => -v 4 | (0, 1) => 0 | (0, 2) => -v 1 - v 4
        | (1, 0) => v 0 | (1, 1) => -v 2 | (1, 2) => v 1
        | (2, 0) => v 2 | (2, 1) => v 3 | (2, 2) => v 4, by
        rw [mem_opKerQ_hQutritRank4G3Three_iff]; refine ⟨by ring, rfl, by ring, by ring⟩⟩
      left_inv := fun M => by
        obtain ⟨h0, h1, h2, h3⟩ := (mem_opKerQ_hQutritRank4G3Three_iff M.val).mp M.2
        apply Subtype.ext; ext ⟨a, b⟩; fin_cases a <;> fin_cases b
        · change -M.val (2, 2) = M.val (0, 0); linear_combination -h0
        · change 0 = M.val (0, 1); exact h1.symm
        · change -M.val (1, 2) - M.val (2, 2) = M.val (0, 2); linear_combination -h2
        · rfl
        · change -M.val (2, 0) = M.val (1, 1); linear_combination -h3
        · rfl
        · rfl
        · rfl
        · rfl
      right_inv := fun v => by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl }
  rw [e.finrank_eq]; simp

/-- Exact characterization of every 3-site ground state of `hQutritRank4G3Three` in terms of
    `(x, y, z) = (Φ ![1, 2, 1], Φ ![2, 1, 0], Φ ![2, 1, 2])` via 24-step unit propagation! -/
private lemma hQutritRank4G3Three_g3_entries {Φ : QState 3 (Fin 3)}
    (hΦ : Φ ∈ GroundSpace1DOpenQ hQutritRank4G3Three 3) :
    Φ ![0, 0, 0] = 0 ∧ Φ ![0, 0, 1] = 0 ∧ Φ ![0, 0, 2] = 0 ∧
    Φ ![0, 1, 0] = 0 ∧ Φ ![0, 1, 1] = 0 ∧ Φ ![0, 1, 2] = 0 ∧
    Φ ![0, 2, 0] = 0 ∧ Φ ![0, 2, 1] = -Φ ![1, 2, 1] ∧ Φ ![0, 2, 2] = 0 ∧
    Φ ![1, 0, 0] = 0 ∧ Φ ![1, 0, 1] = 0 ∧ Φ ![1, 0, 2] = -Φ ![2, 1, 2] ∧
    Φ ![1, 1, 0] = 0 ∧ Φ ![1, 1, 1] = 0 ∧ Φ ![1, 1, 2] = Φ ![2, 1, 2] ∧
    Φ ![1, 2, 0] = 0 ∧ Φ ![1, 2, 2] = 0 ∧
    Φ ![2, 0, 0] = 0 ∧ Φ ![2, 0, 1] = 0 ∧ Φ ![2, 0, 2] = -Φ ![2, 1, 2] ∧
    Φ ![2, 1, 1] = 0 ∧
    Φ ![2, 2, 0] = 0 ∧ Φ ![2, 2, 1] = 0 ∧ Φ ![2, 2, 2] = 0 := by
  have hb0 : ∀ c : Fin 3,
      Φ ![0, 0, c] + Φ ![2, 2, c] = 0 ∧ Φ ![0, 1, c] = 0 ∧
      Φ ![0, 2, c] + Φ ![1, 2, c] + Φ ![2, 2, c] = 0 ∧ Φ ![1, 1, c] + Φ ![2, 0, c] = 0 := fun c => by
    have hsat := (applyTwoSiteQ_eq_zero_iff hQutritRank4G3Three (by decide : (0 : Fin 3) ≠ ⟨1, by decide⟩) Φ).mp
      (hΦ 0 (by decide)) ![c, c, c]
    rw [mem_opKerQ_hQutritRank4G3Three_iff] at hsat
    have hset : ∀ a b : Fin 3, setTwoQ ![c, c, c] 0 ⟨1, by decide⟩ a b = ![a, b, c] := fun a b => by funext k; fin_cases k <;> simp [setTwoQ]
    simpa only [sliceQ, hset] using hsat
  have hb1 : ∀ a : Fin 3,
      Φ ![a, 0, 0] + Φ ![a, 2, 2] = 0 ∧ Φ ![a, 0, 1] = 0 ∧
      Φ ![a, 0, 2] + Φ ![a, 1, 2] + Φ ![a, 2, 2] = 0 ∧ Φ ![a, 1, 1] + Φ ![a, 2, 0] = 0 := fun a => by
    have hsat := (applyTwoSiteQ_eq_zero_iff hQutritRank4G3Three (by decide : (1 : Fin 3) ≠ ⟨2, by decide⟩) Φ).mp
      (hΦ 1 (by decide)) ![a, a, a]
    rw [mem_opKerQ_hQutritRank4G3Three_iff] at hsat
    have hset : ∀ b c : Fin 3, setTwoQ ![a, a, a] 1 ⟨2, by decide⟩ b c = ![a, b, c] := fun b c => by funext k; fin_cases k <;> simp [setTwoQ]
    simpa only [sliceQ, hset] using hsat
  have e010 : Φ ![0, 1, 0] = 0 := (hb0 0).2.1
  have e011 : Φ ![0, 1, 1] = 0 := (hb0 1).2.1
  have e012 : Φ ![0, 1, 2] = 0 := (hb0 2).2.1
  have e001 : Φ ![0, 0, 1] = 0 := (hb1 0).2.1
  have e101 : Φ ![1, 0, 1] = 0 := (hb1 1).2.1
  have e201 : Φ ![2, 0, 1] = 0 := (hb1 2).2.1
  have e020 : Φ ![0, 2, 0] = 0 := by linear_combination (hb1 0).2.2.2 - e011
  have e221 : Φ ![2, 2, 1] = 0 := by linear_combination (hb0 1).1 - e001
  have e111 : Φ ![1, 1, 1] = 0 := by linear_combination (hb0 1).2.2.2 - e201
  have e021 : Φ ![0, 2, 1] = -Φ ![1, 2, 1] := by linear_combination (hb0 1).2.2.1 - e221
  have e120 : Φ ![1, 2, 0] = 0 := by linear_combination (hb1 1).2.2.2 - e111
  have e220 : Φ ![2, 2, 0] = 0 := by linear_combination (hb0 0).2.2.1 - e020 - e120
  have e211 : Φ ![2, 1, 1] = 0 := by linear_combination (hb1 2).2.2.2 - e220
  have e000 : Φ ![0, 0, 0] = 0 := by linear_combination (hb0 0).1 - e220
  have e022 : Φ ![0, 2, 2] = 0 := by linear_combination (hb1 0).1 - e000
  have e002 : Φ ![0, 0, 2] = 0 := by linear_combination (hb1 0).2.2.1 - e012 - e022
  have e222 : Φ ![2, 2, 2] = 0 := by linear_combination (hb0 2).1 - e002
  have e122 : Φ ![1, 2, 2] = 0 := by linear_combination (hb0 2).2.2.1 - e022 - e222
  have e100 : Φ ![1, 0, 0] = 0 := by linear_combination (hb1 1).1 - e122
  have e200 : Φ ![2, 0, 0] = 0 := by linear_combination (hb1 2).1 - e222
  have e202 : Φ ![2, 0, 2] = -Φ ![2, 1, 2] := by linear_combination (hb1 2).2.2.1 - e222
  have e110 : Φ ![1, 1, 0] = 0 := by linear_combination (hb0 0).2.2.2 - e200
  have e112 : Φ ![1, 1, 2] = Φ ![2, 1, 2] := by linear_combination (hb0 2).2.2.2 - e202
  have e102 : Φ ![1, 0, 2] = -Φ ![2, 1, 2] := by linear_combination (hb1 1).2.2.1 - e112 - e122
  exact ⟨e000, e001, e002, e010, e011, e012, e020, e021, e022, e100, e101, e102,
    e110, e111, e112, e120, e122, e200, e201, e202, e211, e220, e221, e222⟩

theorem finrank_g3_hQutritRank4G3Three :
    Module.finrank ℂ (GroundSpace1DOpenQ hQutritRank4G3Three 3) = 3 := by
  let invFun : (Fin 3 → ℂ) → QState 3 (Fin 3) := fun v s =>
    match s 0, s 1, s 2 with
    | 0, 2, 1 => -v 0 | 1, 2, 1 => v 0
    | 2, 1, 0 => v 1
    | 1, 0, 2 => -v 2 | 1, 1, 2 => v 2 | 2, 0, 2 => -v 2 | 2, 1, 2 => v 2
    | _, _, _ => 0
  have hinv_mem : ∀ v : Fin 3 → ℂ, invFun v ∈ GroundSpace1DOpenQ hQutritRank4G3Three 3 := fun v i hi => by
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
    rw [applyTwoSiteQ_eq_zero_iff hQutritRank4G3Three hne]; intro t
    rw [mem_opKerQ_hQutritRank4G3Three_iff]
    fin_cases i
    · generalize ht2 : t 2 = c; fin_cases c <;> simp [sliceQ, setTwoQ, invFun, ht2]
    · generalize ht0 : t 0 = c; fin_cases c <;> simp [sliceQ, setTwoQ, invFun, ht0]
    · exact absurd hi (by decide)
  let e : GroundSpace1DOpenQ hQutritRank4G3Three 3 ≃ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun Φ => ![Φ.val ![1, 2, 1], Φ.val ![2, 1, 0], Φ.val ![2, 1, 2]]
      invFun := fun v => ⟨invFun v, hinv_mem v⟩
      left_inv := fun Φ => by
        obtain ⟨e000, e001, e002, e010, e011, e012, e020, e021, e022, e100, e101, e102,
          e110, e111, e112, e120, e122, e200, e201, e202, e211, e220, e221, e222⟩ :=
          hQutritRank4G3Three_g3_entries Φ.2
        apply Subtype.ext; ext s
        have hs : s = ![s 0, s 1, s 2] := by funext k; fin_cases k <;> rfl
        rw [hs]; generalize s 0 = a; generalize s 1 = b; generalize s 2 = c
        fin_cases a <;> fin_cases b <;> fin_cases c <;>
          simp [invFun, e000, e001, e002, e010, e011, e012, e020, e021, e022, e100, e101, e102,
            e110, e111, e112, e120, e122, e200, e201, e202, e211, e220, e221, e222]
      right_inv := fun v => by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl }
  rw [e.finrank_eq]; simp

theorem isFF1DOpenQ_hQutritRank4G3Three_five : IsFF1DOpenQ hQutritRank4G3Three 5 := by
  let vecs : Fin 5 → Qudit 3 := ![ ![0, 1, 1], ![-1, 1, 0], ![0, 0, 1], ![0, 1, 0], ![1, 0, 0] ]
  have hne : ∀ i : Fin 5, vecs i ≠ 0 := fun i => by
    fin_cases i
    · intro h0; exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [vecs] using congr_fun h0 1)
    · intro h0; exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [vecs] using congr_fun h0 1)
    · intro h0; exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [vecs] using congr_fun h0 2)
    · intro h0; exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [vecs] using congr_fun h0 1)
    · intro h0; exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [vecs] using congr_fun h0 0)
  refine ⟨prodStateQ vecs, prodStateQ_ne_zero hne, fun i hi => ?_⟩
  have hne_i : i ≠ ⟨i.val + 1, hi⟩ := by intro e; have := congr_arg Fin.val e; simp at this
  rw [applyTwoSiteQ_eq_zero_iff hQutritRank4G3Three hne_i]; intro t
  rw [sliceQ_prodStateQ vecs hne_i t]
  refine (opKerQ hQutritRank4G3Three).smul_mem _ ?_
  rw [mem_opKerQ_hQutritRank4G3Three_iff]
  fin_cases i <;> simp [vecs, tensorVecQ] at hi ⊢

theorem not_isFF1DOpenQ_hQutritRank4G3Three_six : ¬ IsFF1DOpenQ hQutritRank4G3Three 6 := by
  rintro ⟨Ψ, hΨ_ne, hΨ_sat⟩
  apply hΨ_ne; ext s
  -- Every 3-site window of `Ψ` obeys `hQutritRank4G3Three_g3_entries`!
  have hwin3 : ∀ (off : ℕ) (hoff : off + 3 ≤ 6) (bg : Fin 6 → Fin 3),
      (fun u : Fin 3 → Fin 3 => Ψ (fun k => if hk : off ≤ k.val ∧ k.val < off + 3 then u ⟨k.val - off, by omega⟩ else bg k)) ∈
        GroundSpace1DOpenQ hQutritRank4G3Three 3 := fun off hoff bg =>
    window_mem_groundSpace1DOpenQ hoff hΨ_sat bg
  -- Helper: if any 3-site window `(s off, s (off+1), s (off+2))` is NOT among the 7 allowed 3-words, `Ψ s = 0`!
  have h3_kill : ∀ (off : ℕ) (hoff : off + 3 ≤ 6),
      let w0 := s ⟨off, by omega⟩; let w1 := s ⟨off + 1, by omega⟩; let w2 := s ⟨off + 2, by omega⟩
      (w0, w1, w2) ∉ ({(0, 2, 1), (1, 2, 1), (2, 1, 0), (1, 0, 2), (1, 1, 2), (2, 0, 2), (2, 1, 2)} :
        Set (Fin 3 × Fin 3 × Fin 3)) → Ψ s = 0 := by
    intro off hoff w0 w1 w2 hnot
    let Φw : QState 3 (Fin 3) := fun u =>
      Ψ (fun k => if hk : off ≤ k.val ∧ k.val < off + 3 then u ⟨k.val - off, by omega⟩ else s k)
    have heq : Ψ s = Φw ![w0, w1, w2] := by
      dsimp only [Φw]; apply congr_arg Ψ; funext k; split_ifs with hk
      · have hcase : k.val = off ∨ k.val = off + 1 ∨ k.val = off + 2 := by omega
        rcases hcase with h0 | h1 | h2
        · have hidx : (⟨k.val - off, by omega⟩ : Fin 3) = 0 := Fin.ext (by dsimp; omega)
          have hk0 : k = ⟨off, by omega⟩ := Fin.ext h0
          rw [hidx, hk0]; rfl
        · have hidx : (⟨k.val - off, by omega⟩ : Fin 3) = 1 := Fin.ext (by dsimp; omega)
          have hk1 : k = ⟨off + 1, by omega⟩ := Fin.ext h1
          rw [hidx, hk1]; rfl
        · have hidx : (⟨k.val - off, by omega⟩ : Fin 3) = 2 := Fin.ext (by dsimp; omega)
          have hk2 : k = ⟨off + 2, by omega⟩ := Fin.ext h2
          rw [hidx, hk2]; rfl
      · rfl
    rw [heq]
    have hE := hQutritRank4G3Three_g3_entries (hwin3 off hoff s)
    change Φw ![w0, w1, w2] = 0
    have hE' : Φw ![0, 0, 0] = 0 ∧ Φw ![0, 0, 1] = 0 ∧ Φw ![0, 0, 2] = 0 ∧
        Φw ![0, 1, 0] = 0 ∧ Φw ![0, 1, 1] = 0 ∧ Φw ![0, 1, 2] = 0 ∧
        Φw ![0, 2, 0] = 0 ∧ Φw ![0, 2, 1] = -Φw ![1, 2, 1] ∧ Φw ![0, 2, 2] = 0 ∧
        Φw ![1, 0, 0] = 0 ∧ Φw ![1, 0, 1] = 0 ∧ Φw ![1, 0, 2] = -Φw ![2, 1, 2] ∧
        Φw ![1, 1, 0] = 0 ∧ Φw ![1, 1, 1] = 0 ∧ Φw ![1, 1, 2] = Φw ![2, 1, 2] ∧
        Φw ![1, 2, 0] = 0 ∧ Φw ![1, 2, 2] = 0 ∧
        Φw ![2, 0, 0] = 0 ∧ Φw ![2, 0, 1] = 0 ∧ Φw ![2, 0, 2] = -Φw ![2, 1, 2] ∧
        Φw ![2, 1, 1] = 0 ∧
        Φw ![2, 2, 0] = 0 ∧ Φw ![2, 2, 1] = 0 ∧ Φw ![2, 2, 2] = 0 := hE
    revert hnot; generalize w0 = a; generalize w1 = b; generalize w2 = c; intro hnot
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first | exact hE'.1 | exact hE'.2.1 | exact hE'.2.2.1 |
        exact hE'.2.2.2.1 | exact hE'.2.2.2.2.1 | exact hE'.2.2.2.2.2.1 | exact hE'.2.2.2.2.2.2.1 |
        exact hE'.2.2.2.2.2.2.2.2.1 | exact hE'.2.2.2.2.2.2.2.2.2.1 | exact hE'.2.2.2.2.2.2.2.2.2.2.1 |
        exact hE'.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact hE'.2.2.2.2.2.2.2.2.2.2.2.2.2.1 |
        exact hE'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact hE'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 |
        exact hE'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact hE'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 |
        exact hE'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact hE'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 |
        exact hE'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact hE'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 |
        exact absurd (by simp) hnot
  -- Helper: any 4-site window `(2, 1, 0, c)` or `(a, 2, 1, 2)` kills `Ψ s = 0`!
  have h4_kill_210 : ∀ (off : ℕ) (hoff : off + 4 ≤ 6),
      s ⟨off, by omega⟩ = 2 → s ⟨off + 1, by omega⟩ = 1 → s ⟨off + 2, by omega⟩ = 0 → Ψ s = 0 := by
    intro off hoff h0 h1 h2
    generalize hc : s ⟨off + 3, by omega⟩ = c
    have h2' : s ⟨off + 1 + 1, by omega⟩ = 0 := by convert h2 using 2
    fin_cases c
    · have hc' : s ⟨off + 1 + 2, by omega⟩ = 0 := hc
      exact h3_kill (off + 1) (by omega) (by simp [h1, h2', hc'])
    · have hc' : s ⟨off + 1 + 2, by omega⟩ = 1 := hc
      exact h3_kill (off + 1) (by omega) (by simp [h1, h2', hc'])
    · -- `(2, 1, 0, 2)`: by `G_3` at `off + 1`, `Ψ(... 2, 1, 0, 2 ...) = -Ψ(... 2, 1, 1, 2 ...) = 0` (since `(2, 1, 1)` vanishes at `off`)!
      let Φ1 : QState 3 (Fin 3) := fun u =>
        Ψ (fun k => if hk : off + 1 ≤ k.val ∧ k.val < off + 1 + 3 then u ⟨k.val - (off + 1), by omega⟩ else s k)
      have hE1 := hQutritRank4G3Three_g3_entries (hwin3 (off + 1) (by omega) s)
      have h102 : Φ1 ![1, 0, 2] = -Φ1 ![2, 1, 2] := hE1.2.2.2.2.2.2.2.2.2.2.2.1
      have h112 : Φ1 ![1, 1, 2] = Φ1 ![2, 1, 2] := hE1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hlhs : Φ1 ![1, 0, 2] = Ψ s := by
        dsimp only [Φ1]; apply congr_arg Ψ; funext k; split_ifs with hk
        · have hcase : k.val = off + 1 ∨ k.val = off + 2 ∨ k.val = off + 3 := by omega
          rcases hcase with ha | hb | hc0
          · have hidx : (⟨k.val - (off + 1), by omega⟩ : Fin 3) = 0 := Fin.ext (by dsimp; omega)
            have hk0 : k = ⟨off + 1, by omega⟩ := Fin.ext ha; rw [hidx, hk0, h1]; rfl
          · have hidx : (⟨k.val - (off + 1), by omega⟩ : Fin 3) = 1 := Fin.ext (by dsimp; omega)
            have hk0 : k = ⟨off + 2, by omega⟩ := Fin.ext hb; rw [hidx, hk0, h2]; rfl
          · have hidx : (⟨k.val - (off + 1), by omega⟩ : Fin 3) = 2 := Fin.ext (by dsimp; omega)
            have hk0 : k = ⟨off + 3, by omega⟩ := Fin.ext hc0; rw [hidx, hk0, hc]; rfl
        · rfl
      have hE1_rel : Ψ s = -Φ1 ![1, 1, 2] := by rw [← hlhs, h102, h112]
      rw [hE1_rel]
      let s' : Fin 6 → Fin 3 := Function.update s ⟨off + 2, by omega⟩ 1
      let Φ0 : QState 3 (Fin 3) := fun u =>
        Ψ (fun k => if hk : off ≤ k.val ∧ k.val < off + 3 then u ⟨k.val - off, by omega⟩ else s' k)
      have hE0 := hQutritRank4G3Three_g3_entries (hwin3 off (by omega) s')
      have h211 : Φ0 ![2, 1, 1] = 0 := hE0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hzero : Φ1 ![1, 1, 2] = Φ0 ![2, 1, 1] := by
        dsimp only [Φ1, Φ0]; apply congr_arg Ψ; funext k
        by_cases hk0 : k.val = off
        · have hn1 : ¬ (off + 1 ≤ k.val ∧ k.val < off + 1 + 3) := by omega
          have hy0 : off ≤ k.val ∧ k.val < off + 3 := by omega
          have hidx : (⟨k.val - off, by omega⟩ : Fin 3) = 0 := Fin.ext (by dsimp; omega)
          have hkeq : k = ⟨off, by omega⟩ := Fin.ext hk0
          simp only [hn1, hy0, ↓reduceDIte, hidx]; rw [hkeq, h0]; rfl
        · by_cases hk1 : k.val = off + 1
          · have hy1 : off + 1 ≤ k.val ∧ k.val < off + 1 + 3 := by omega
            have hy0 : off ≤ k.val ∧ k.val < off + 3 := by omega
            have hidx1 : (⟨k.val - (off + 1), by omega⟩ : Fin 3) = 0 := Fin.ext (by dsimp; omega)
            have hidx0 : (⟨k.val - off, by omega⟩ : Fin 3) = 1 := Fin.ext (by dsimp; omega)
            simp only [hy1, hy0, hidx1, hidx0]; rfl
          · by_cases hk2 : k.val = off + 2
            · have hy1 : off + 1 ≤ k.val ∧ k.val < off + 1 + 3 := by omega
              have hy0 : off ≤ k.val ∧ k.val < off + 3 := by omega
              have hidx1 : (⟨k.val - (off + 1), by omega⟩ : Fin 3) = 1 := Fin.ext (by dsimp; omega)
              have hidx0 : (⟨k.val - off, by omega⟩ : Fin 3) = 2 := Fin.ext (by dsimp; omega)
              simp only [hy1, hy0, hidx1, hidx0]; rfl
            · by_cases hk3 : k.val = off + 3
              · have hy1 : off + 1 ≤ k.val ∧ k.val < off + 1 + 3 := by omega
                have hn0 : ¬ (off ≤ k.val ∧ k.val < off + 3) := by omega
                have hidx1 : (⟨k.val - (off + 1), by omega⟩ : Fin 3) = 2 := Fin.ext (by dsimp; omega)
                have hkeq : k = ⟨off + 3, by omega⟩ := Fin.ext hk3
                have hne2 : (⟨off + 3, by omega⟩ : Fin 6) ≠ ⟨off + 2, by omega⟩ := by
                  intro e; have h := congr_arg Fin.val e; dsimp at h; omega
                simp only [hy1, hn0, ↓reduceDIte, hidx1, s', Function.update_apply]
                rw [hkeq]; simp only [hne2, ite_false, hc]; rfl
              · have hn1 : ¬ (off + 1 ≤ k.val ∧ k.val < off + 1 + 3) := by omega
                have hn0 : ¬ (off ≤ k.val ∧ k.val < off + 3) := by omega
                have hne2 : k ≠ ⟨off + 2, by omega⟩ := fun e => hk2 (congr_arg Fin.val e)
                simp only [hn1, hn0, ↓reduceDIte, s', Function.update_apply, hne2, ite_false]
      rw [hzero, h211, neg_zero]
  have h4_kill_a212 : ∀ (off : ℕ) (hoff : off + 4 ≤ 6),
      s ⟨off + 1, by omega⟩ = 2 → s ⟨off + 2, by omega⟩ = 1 → s ⟨off + 3, by omega⟩ = 2 → Ψ s = 0 := by
    intro off hoff h1 h2 h3
    -- By `G_3` at `off + 1`: `Ψ(... a, 2, 1, 2 ...) = -Ψ(... a, 2, 0, 2 ...) = 0` (since `(a, 2, 0)` vanishes for ALL `a` at `off`)!
    let Φ1 : QState 3 (Fin 3) := fun u =>
      Ψ (fun k => if hk : off + 1 ≤ k.val ∧ k.val < off + 1 + 3 then u ⟨k.val - (off + 1), by omega⟩ else s k)
    have hE1 := hQutritRank4G3Three_g3_entries (hwin3 (off + 1) (by omega) s)
    have h202 : Φ1 ![2, 0, 2] = -Φ1 ![2, 1, 2] := hE1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hlhs : Φ1 ![2, 1, 2] = Ψ s := by
      dsimp only [Φ1]; apply congr_arg Ψ; funext k; split_ifs with hk
      · have hcase : k.val = off + 1 ∨ k.val = off + 2 ∨ k.val = off + 3 := by omega
        rcases hcase with ha | hb | hc
        · have hidx : (⟨k.val - (off + 1), by omega⟩ : Fin 3) = 0 := Fin.ext (by dsimp; omega)
          have hk0 : k = ⟨off + 1, by omega⟩ := Fin.ext ha; rw [hidx, hk0, h1]; rfl
        · have hidx : (⟨k.val - (off + 1), by omega⟩ : Fin 3) = 1 := Fin.ext (by dsimp; omega)
          have hk0 : k = ⟨off + 2, by omega⟩ := Fin.ext hb; rw [hidx, hk0, h2]; rfl
        · have hidx : (⟨k.val - (off + 1), by omega⟩ : Fin 3) = 2 := Fin.ext (by dsimp; omega)
          have hk0 : k = ⟨off + 3, by omega⟩ := Fin.ext hc; rw [hidx, hk0, h3]; rfl
      · rfl
    have hE1_rel : Ψ s = -Φ1 ![2, 0, 2] := by rw [← hlhs, h202, neg_neg]
    rw [hE1_rel]
    let s' : Fin 6 → Fin 3 := Function.update s ⟨off + 2, by omega⟩ 0
    let Φ0 : QState 3 (Fin 3) := fun u =>
      Ψ (fun k => if hk : off ≤ k.val ∧ k.val < off + 3 then u ⟨k.val - off, by omega⟩ else s' k)
    have hE0 := hQutritRank4G3Three_g3_entries (hwin3 off (by omega) s')
    generalize ha : s ⟨off, by omega⟩ = a
    have hzero : Φ1 ![2, 0, 2] = Φ0 ![a, 2, 0] := by
      dsimp only [Φ1, Φ0]; apply congr_arg Ψ; funext k
      by_cases hk0 : k.val = off
      · have hn1 : ¬ (off + 1 ≤ k.val ∧ k.val < off + 1 + 3) := by omega
        have hy0 : off ≤ k.val ∧ k.val < off + 3 := by omega
        have hidx : (⟨k.val - off, by omega⟩ : Fin 3) = 0 := Fin.ext (by dsimp; omega)
        have hkeq : k = ⟨off, by omega⟩ := Fin.ext hk0
        simp only [hn1, hy0, ↓reduceDIte, hidx]; rw [hkeq, ha]; rfl
      · by_cases hk1 : k.val = off + 1
        · have hy1 : off + 1 ≤ k.val ∧ k.val < off + 1 + 3 := by omega
          have hy0 : off ≤ k.val ∧ k.val < off + 3 := by omega
          have hidx1 : (⟨k.val - (off + 1), by omega⟩ : Fin 3) = 0 := Fin.ext (by dsimp; omega)
          have hidx0 : (⟨k.val - off, by omega⟩ : Fin 3) = 1 := Fin.ext (by dsimp; omega)
          simp only [hy1, hy0, hidx1, hidx0]; rfl
        · by_cases hk2 : k.val = off + 2
          · have hy1 : off + 1 ≤ k.val ∧ k.val < off + 1 + 3 := by omega
            have hy0 : off ≤ k.val ∧ k.val < off + 3 := by omega
            have hidx1 : (⟨k.val - (off + 1), by omega⟩ : Fin 3) = 1 := Fin.ext (by dsimp; omega)
            have hidx0 : (⟨k.val - off, by omega⟩ : Fin 3) = 2 := Fin.ext (by dsimp; omega)
            simp only [hy1, hy0, hidx1, hidx0]; rfl
          · by_cases hk3 : k.val = off + 3
            · have hy1 : off + 1 ≤ k.val ∧ k.val < off + 1 + 3 := by omega
              have hn0 : ¬ (off ≤ k.val ∧ k.val < off + 3) := by omega
              have hidx1 : (⟨k.val - (off + 1), by omega⟩ : Fin 3) = 2 := Fin.ext (by dsimp; omega)
              have hkeq : k = ⟨off + 3, by omega⟩ := Fin.ext hk3
              have hne2 : (⟨off + 3, by omega⟩ : Fin 6) ≠ ⟨off + 2, by omega⟩ := by
                intro e; have h := congr_arg Fin.val e; dsimp at h; omega
              simp only [hy1, hn0, ↓reduceDIte, hidx1, s', Function.update_apply]
              rw [hkeq]; simp only [hne2, ite_false, h3]; rfl
            · have hn1 : ¬ (off + 1 ≤ k.val ∧ k.val < off + 1 + 3) := by omega
              have hn0 : ¬ (off ≤ k.val ∧ k.val < off + 3) := by omega
              have hne2 : k ≠ ⟨off + 2, by omega⟩ := fun e => hk2 (congr_arg Fin.val e)
              simp only [hn1, hn0, ↓reduceDIte, s', Function.update_apply, hne2, ite_false]
    rw [hzero]
    have h020 : Φ0 ![0, 2, 0] = 0 := hE0.2.2.2.2.2.2.1
    have h120 : Φ0 ![1, 2, 0] = 0 := hE0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h220 : Φ0 ![2, 2, 0] = 0 := hE0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    fin_cases a
    · change -Φ0 ![0, 2, 0] = 0; rw [h020, neg_zero]
    · change -Φ0 ![1, 2, 0] = 0; rw [h120, neg_zero]
    · change -Φ0 ![2, 2, 0] = 0; rw [h220, neg_zero]
  -- Now DAG depth = 3 eliminates EVERY `s : Fin 6 → Fin 3`!
  by_contra hne0
  have hmem : ∀ (off : ℕ) (hoff : off + 3 ≤ 6),
      (s ⟨off, by omega⟩, s ⟨off + 1, by omega⟩, s ⟨off + 2, by omega⟩) ∈
        ({(0, 2, 1), (1, 2, 1), (2, 1, 0), (1, 0, 2), (1, 1, 2), (2, 0, 2), (2, 1, 2)} : Set (Fin 3 × Fin 3 × Fin 3)) :=
    fun off hoff => by by_contra hnot; exact hne0 (h3_kill off hoff hnot)
  have h012 := hmem 0 (by decide)
  have h123 := hmem 1 (by decide)
  have h234 := hmem 2 (by decide)
  have h345 := hmem 3 (by decide)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h012 h123 h234 h345
  rcases h012 with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
  · -- `(0, 2, 1)`: `h123` forces `s 3 ∈ {0, 2}`: `0 → h4_kill_210 1`, `2 → h4_kill_a212 0`!
    rcases h123 with ⟨e1, _, _⟩ | ⟨e1, _, _⟩ | ⟨_, _, e3⟩ | ⟨e1, _, _⟩ | ⟨e1, _, _⟩ | ⟨_, e2, _⟩ | ⟨_, _, e3⟩ <;>
      first | (rw [h1] at e1; contradiction) | (rw [h2] at e2; contradiction) |
        exact hne0 (h4_kill_210 1 (by decide) h1 h2 e3) |
        exact hne0 (h4_kill_a212 0 (by decide) h1 h2 e3)
  · -- `(1, 2, 1)`: same!
    rcases h123 with ⟨e1, _, _⟩ | ⟨e1, _, _⟩ | ⟨_, _, e3⟩ | ⟨e1, _, _⟩ | ⟨e1, _, _⟩ | ⟨_, e2, _⟩ | ⟨_, _, e3⟩ <;>
      first | (rw [h1] at e1; contradiction) | (rw [h2] at e2; contradiction) |
        exact hne0 (h4_kill_210 1 (by decide) h1 h2 e3) |
        exact hne0 (h4_kill_a212 0 (by decide) h1 h2 e3)
  · -- `(2, 1, 0)`: killed directly at `off = 0`!
    exact hne0 (h4_kill_210 0 (by decide) h0 h1 h2)
  · -- `(1, 0, 2)`: `h123` forces `(0, 2, 1)` (`s 3 = 1`), then `h234` forces `s 4 ∈ {0, 2}` → killed!
    rcases h123 with ⟨_, _, e3⟩ | ⟨e1, _, _⟩ | ⟨e1, _, _⟩ | ⟨e1, _, _⟩ | ⟨e1, _, _⟩ | ⟨e1, _, _⟩ | ⟨e1, _, _⟩
    · rcases h234 with ⟨e2, _, _⟩ | ⟨e2, _, _⟩ | ⟨_, _, e4⟩ | ⟨e2, _, _⟩ | ⟨e2, _, _⟩ | ⟨_, e3', _⟩ | ⟨_, _, e4⟩ <;>
        first | (rw [h2] at e2; contradiction) | (rw [e3] at e3'; contradiction) |
          exact hne0 (h4_kill_210 2 (by decide) h2 e3 e4) |
          exact hne0 (h4_kill_a212 1 (by decide) h2 e3 e4)
    all_goals (rw [h1] at e1; contradiction)
  · -- `(1, 1, 2)`: `h123` forces `(1, 2, 1)` (`s 3 = 1`), then `h234` forces `s 4 ∈ {0, 2}` → killed!
    rcases h123 with ⟨e1, _, _⟩ | ⟨_, _, e3⟩ | ⟨e1, _, _⟩ | ⟨_, e2, _⟩ | ⟨_, e2, _⟩ | ⟨e1, _, _⟩ | ⟨e1, _, _⟩
    · rw [h1] at e1; contradiction
    · rcases h234 with ⟨e2, _, _⟩ | ⟨e2, _, _⟩ | ⟨_, _, e4⟩ | ⟨e2, _, _⟩ | ⟨e2, _, _⟩ | ⟨_, e3', _⟩ | ⟨_, _, e4⟩ <;>
        first | (rw [h2] at e2; contradiction) | (rw [e3] at e3'; contradiction) |
          exact hne0 (h4_kill_210 2 (by decide) h2 e3 e4) |
          exact hne0 (h4_kill_a212 1 (by decide) h2 e3 e4)
    all_goals first | (rw [h1] at e1; contradiction) | (rw [h2] at e2; contradiction)
  · -- `(2, 0, 2)`: `h123` forces `(0, 2, 1)` (`s 3 = 1`), then `h234` forces `s 4 ∈ {0, 2}` → killed!
    rcases h123 with ⟨_, _, e3⟩ | ⟨e1, _, _⟩ | ⟨e1, _, _⟩ | ⟨e1, _, _⟩ | ⟨e1, _, _⟩ | ⟨e1, _, _⟩ | ⟨e1, _, _⟩
    · rcases h234 with ⟨e2, _, _⟩ | ⟨e2, _, _⟩ | ⟨_, _, e4⟩ | ⟨e2, _, _⟩ | ⟨e2, _, _⟩ | ⟨_, e3', _⟩ | ⟨_, _, e4⟩ <;>
        first | (rw [h2] at e2; contradiction) | (rw [e3] at e3'; contradiction) |
          exact hne0 (h4_kill_210 2 (by decide) h2 e3 e4) |
          exact hne0 (h4_kill_a212 1 (by decide) h2 e3 e4)
    all_goals (rw [h1] at e1; contradiction)
  · -- `(2, 1, 2)`: `h123` forces `(1, 2, 1)` (`s 3 = 1`), then `h234` forces `s 4 ∈ {0, 2}` → killed!
    rcases h123 with ⟨e1, _, _⟩ | ⟨_, _, e3⟩ | ⟨e1, _, _⟩ | ⟨_, e2, _⟩ | ⟨_, e2, _⟩ | ⟨e1, _, _⟩ | ⟨e1, _, _⟩
    · rw [h1] at e1; contradiction
    · rcases h234 with ⟨e2, _, _⟩ | ⟨e2, _, _⟩ | ⟨_, _, e4⟩ | ⟨e2, _, _⟩ | ⟨e2, _, _⟩ | ⟨_, e3', _⟩ | ⟨_, _, e4⟩ <;>
        first | (rw [h2] at e2; contradiction) | (rw [e3] at e3'; contradiction) |
          exact hne0 (h4_kill_210 2 (by decide) h2 e3 e4) |
          exact hne0 (h4_kill_a212 1 (by decide) h2 e3 e4)
    all_goals first | (rw [h1] at e1; contradiction) | (rw [h2] at e2; contradiction)

/-- **Theorem B-H2 — Exact General Qutrit Rank-4 `g_3 = 3` 1D Open Cutoff (`= 6`)**:
    1. **Universal Upper Bound**: For EVERY `h : TwoQuditOp 3` (no PSD or symmetry needed) with
       `dim opKerQ h = 5` (`rank h = 4`) and `dim G_3(h) = 3`, `IsFF1DOpenQ h 6 → ∀ L, IsFF1DOpenQ h L`.
    2. **Exact Sharpness**: `hQutritRank4G3Three` is PSD, has `dim opKerQ = 5`, `dim G_3 = 3`,
       is frustration-free at `L = 5`, and is frustrated at `L = 6`! -/
theorem qutrit_rank_four_g3_three_1d_open_cutoff_exact :
    (∀ h : TwoQuditOp 3, Module.finrank ℂ (opKerQ h) = 5 →
      Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 3 →
      IsFF1DOpenQ h 6 → ∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (opKerQ h) = 5 ∧
      Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 3 ∧
      IsFF1DOpenQ h 5 ∧ ¬ IsFF1DOpenQ h 6) :=
  ⟨fun h hK h3 h6 => qutrit_dimK_five_g3_three_1d_open_cutoff_upper h hK h3 h6,
   ⟨hQutritRank4G3Three, posSemidef_hQutritRank4G3Three, finrank_opKerQ_hQutritRank4G3Three,
    finrank_g3_hQutritRank4G3Three, isFF1DOpenQ_hQutritRank4G3Three_five,
    not_isFF1DOpenQ_hQutritRank4G3Three_six⟩⟩

end Rank4G3Three

end PU2
