module

public import PU2.BosonicUpper

@[expose] public section


/-!
# PU2.LowRankProduct: Universal Product Ground States & All-Geometry FF for Low-Rank Interactions

For **arbitrary** (not necessarily exchange-symmetric, not necessarily Hermitian/PSD) nearest-neighbour
two-qudit interactions `h : TwoQuditOp d`, we prove an unconditional arbitrary-`d` algebraic-geometric
universality theorem:

1. **Regular Sequence Linear Independence** (`isRegular_deg2_linearIndependent`):
   Any homogeneous degree-2 regular sequence `rs` of length `d` in `S = ℂ[X_0, ..., X_{d-1}]`
   is `ℂ`-linearly independent.
2. **Low Symmetric-Rank Product-State Existence** (`exists_prodState_of_symRank_lt`):
   Let `symQuadSpace h := (rowSpaceQ h).map quadPoly ⊆ ℂ[X_0, ..., X_{d-1}]_2` be the space of
   quadratic forms induced by the rows of `h` (note `quadPoly` automatically annihilates all
   antisymmetric rows of `h`). Whenever `finrank ℂ (symQuadSpace h) < d` (in particular, whenever
   `finrank ℂ (rowSpaceQ h) < d`, i.e. `rank(h) < d`), there exists a nonzero `u : Qudit d` with
   `tensorVecQ u u ∈ opKerQ h`!
3. **All-4-Geometry Universality** (`low_rank_ff_all_geometries`):
   Every `h : TwoQuditOp d` with `finrank ℂ (rowSpaceQ h) < d` (or even `finrank ℂ (symQuadSpace h) < d`)
   is frustration-free at EVERY lattice size across ALL FOUR geometries:
   1D open (`∀ L`), 1D periodic (`∀ L ≥ 2`), 2D open (`∀ L`), and 2D periodic (`∀ L ≥ 2`).
   (Compare Golod–Shafarevich, which covers `rank ≤ ⌊d²/4⌋` for 1D open only and gives no product
   state or periodic/2D guarantee.)
4. **Anisotropic 2D Universality** (`low_rank_2d_anisotropic_ff`):
   For any pair `(hH, hV)` with `finrank ℂ (rowSpaceQ hH) + finrank ℂ (rowSpaceQ hV) < d`
   (or `finrank ℂ (symQuadSpace hH ⊔ symQuadSpace hV) < d`), there exists a common product state
   `tensorVecQ u u ∈ opKerQ hH ∩ opKerQ hV`, making `(hH, hV)` FF on ALL 2D open grids and ALL
   2D periodic tori (`L ≥ 2`).
5. **Exact Sharpness at `rank(h) = d`** (`low_rank_product_sharp`):
   For EVERY `d ≥ 1`, `diagSameOp d := ∑ i, |i,i⟩⟨i,i| ⪰ 0` has `finrank ℂ (rowSpaceQ (diagSameOp d)) = d`
   and NO nonzero product ground state `tensorVecQ u u ∈ opKerQ (diagSameOp d)`!
-/

namespace PU2

open scoped BigOperators Matrix ComplexOrder Pointwise
open MvPolynomial RingTheory.Sequence

/-- The `ℂ`-linear map sending a two-qudit row vector `r : TwoQudit d` to the homogeneous
    degree-2 polynomial `∑_{i,j} r(i,j) X_i X_j` (which annihilates all antisymmetric rows). -/
noncomputable def quadPolyLin (d : ℕ) : TwoQudit d →ₗ[ℂ] MvPolynomial (Fin d) ℂ where
  toFun := quadPoly
  map_add' r₁ r₂ := by
    simp only [quadPoly, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c r := by
    simp only [quadPoly, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul,
      Finset.smul_sum, MvPolynomial.smul_eq_C_mul, mul_assoc]

/-- The symmetric quadratic-form space `V₂(h) = quadPoly(rowSpaceQ h) ⊆ ℂ[X_0, ..., X_{d-1}]_2`. -/
noncomputable def symQuadSpace {d : ℕ} (h : TwoQuditOp d) :
    Submodule ℂ (MvPolynomial (Fin d) ℂ) :=
  (rowSpaceQ h).map (quadPolyLin d)

lemma symQuadSpace_finrank_le_rowSpace {d : ℕ} (h : TwoQuditOp d) :
    Module.finrank ℂ (symQuadSpace h) ≤ Module.finrank ℂ (rowSpaceQ h) :=
  Submodule.finrank_map_le (quadPolyLin d) (rowSpaceQ h)

lemma symQuadSpace_isHomogeneous {d : ℕ} (h : TwoQuditOp d) :
    ∀ q ∈ symQuadSpace h, q.IsHomogeneous 2 := by
  rintro _ ⟨r, _, rfl⟩
  exact quadPoly_isHomogeneous r

/-- Any homogeneous degree-2 regular sequence `rs` in `S = ℂ[X_0, ..., X_{d-1}]` is
    `ℂ`-linearly independent! -/
theorem isRegular_deg2_linearIndependent {d : ℕ}
    (rs : List (MvPolynomial (Fin d) ℂ))
    (hdeg : ∀ q ∈ rs, q.IsHomogeneous 2)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin d) ℂ) rs) :
    LinearIndependent ℂ (fun i : Fin rs.length => rs[i.val]) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hall
  push Not at hall
  let S_nz : Finset (Fin rs.length) := Finset.univ.filter fun i => c i ≠ 0
  have hne : S_nz.Nonempty := by
    rcases hall with ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let k : Fin rs.length := S_nz.max' hne
  have hk_mem : k ∈ S_nz := Finset.max'_mem S_nz hne
  have hck : c k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
  have hk_max : ∀ i : Fin rs.length, c i ≠ 0 → i.val ≤ k.val := fun i hi =>
    Finset.le_max' S_nz i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  -- Express `rs[k.val]` as a `ℂ`-linear combination of `{rs[i.val] | i < k}`, hence in `Ideal.ofList (rs.take k.val)`!
  have hrk_in : rs[k.val] ∈ Ideal.ofList (rs.take k.val) := by
    have hsplit : (∑ i : Fin rs.length, c i • rs[i.val]) =
        c k • rs[k.val] + ∑ i ∈ Finset.univ.erase k, c i • rs[i.val] :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
    rw [hsplit] at hc
    have hck_eq : c k • rs[k.val] = - ∑ i ∈ Finset.univ.erase k, c i • rs[i.val] :=
      eq_neg_of_add_eq_zero_left hc
    have hsum_in : (∑ i ∈ Finset.univ.erase k, c i • rs[i.val]) ∈ Ideal.ofList (rs.take k.val) := by
      refine Submodule.sum_mem _ fun i hi => ?_
      by_cases hci : c i = 0
      · rw [hci, zero_smul]; exact Ideal.zero_mem _
      · have hik_ne : i ≠ k := (Finset.mem_erase.mp hi).1
        have hik_le : i.val ≤ k.val := hk_max i hci
        have hik_lt : i.val < k.val := by
          have : i.val ≠ k.val := fun e => hik_ne (Fin.ext e)
          omega
        have hmem_take : rs[i.val] ∈ rs.take k.val := by
          have h1 : (rs.take k.val)[i.val]'(by simp; omega) = rs[i.val] := List.getElem_take
          rw [← h1]
          exact List.getElem_mem _
        have hmem_id : rs[i.val] ∈ Ideal.ofList (rs.take k.val) :=
          Ideal.subset_span hmem_take
        rw [MvPolynomial.smul_eq_C_mul]
        exact Ideal.mul_mem_left _ (MvPolynomial.C (c i)) hmem_id
    have hneg_in : c k • rs[k.val] ∈ Ideal.ofList (rs.take k.val) := by
      rw [hck_eq]; exact Submodule.neg_mem _ hsum_in
    have hinv_in : MvPolynomial.C (c k)⁻¹ * (c k • rs[k.val]) ∈ Ideal.ofList (rs.take k.val) :=
      Ideal.mul_mem_left _ _ hneg_in
    rw [MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hck, map_one, one_mul] at hinv_in
    exact hinv_in
  -- Extract regularity of `q := rs[k.val]` on `S ⧸ Ideal.ofList (rs.take k.val)` from `hreg`!
  let q := rs[k.val]
  have hreg_q : IsSMulRegular (MvPolynomial (Fin d) ℂ ⧸ Ideal.ofList (rs.take k.val)) q := by
    have hsplit : rs = rs.take k.val ++ q :: rs.drop (k.val + 1) := by
      conv_lhs => rw [← List.take_append_drop k.val rs]
      rw [← List.cons_getElem_drop_succ (h := k.isLt)]
    rw [hsplit] at hreg
    have hweak := hreg.1
    rw [isWeaklyRegular_append_iff] at hweak
    have hcons := hweak.2
    rw [isWeaklyRegular_cons_iff'] at hcons
    have heq_sub : Ideal.ofList (rs.take k.val) •
        (⊤ : Submodule (MvPolynomial (Fin d) ℂ) (MvPolynomial (Fin d) ℂ)) =
        Ideal.ofList (rs.take k.val) := by rw [smul_eq_mul, Ideal.mul_top]
    let e : (MvPolynomial (Fin d) ℂ ⧸ (Ideal.ofList (rs.take k.val) • (⊤ : Submodule _ _))) ≃ₗ[MvPolynomial (Fin d) ℂ]
        (MvPolynomial (Fin d) ℂ ⧸ Ideal.ofList (rs.take k.val)) :=
      Submodule.quotEquivOfEq _ _ heq_sub
    intro x y hxy
    apply e.symm.injective
    apply hcons.1
    dsimp only at hxy ⊢
    rw [← map_smul, ← map_smul, hxy]
  -- Since `q ∈ Ideal.ofList (rs.take k.val)`, `q • 1 = 0` in the quotient, forcing `1 ∈ Ideal.ofList (rs.take k.val)`!
  have hq1 : q • (Ideal.Quotient.mk (Ideal.ofList (rs.take k.val)) (1 : MvPolynomial (Fin d) ℂ)) =
      q • (0 : MvPolynomial (Fin d) ℂ ⧸ Ideal.ofList (rs.take k.val)) := by
    rw [smul_zero]
    change Ideal.Quotient.mk (Ideal.ofList (rs.take k.val)) (q * 1) = 0
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
    exact hrk_in
  have h1_zero : (Ideal.Quotient.mk (Ideal.ofList (rs.take k.val)) (1 : MvPolynomial (Fin d) ℂ)) = 0 :=
    hreg_q hq1
  have h1_mem : (1 : MvPolynomial (Fin d) ℂ) ∈ Ideal.ofList (rs.take k.val) :=
    (Ideal.Quotient.eq_zero_iff_mem).mp h1_zero
  -- Contradiction: `Ideal.ofList (rs.take k.val) ≤ ker (eval 0)`, so `1 ∈ ker (eval 0)`!
  have hle_ker : Ideal.ofList (rs.take k.val) ≤ RingHom.ker (MvPolynomial.eval (0 : Fin d → ℂ)) := by
    rw [Ideal.ofList, Ideal.span_le]
    intro r hr
    rw [SetLike.mem_coe, RingHom.mem_ker]
    exact eval_zero_of_isHomogeneous_pos (by omega) (hdeg r (List.mem_of_mem_take hr))
  have h1_ker : (1 : MvPolynomial (Fin d) ℂ) ∈ RingHom.ker (MvPolynomial.eval (0 : Fin d → ℂ)) :=
    hle_ker h1_mem
  simp [RingHom.mem_ker] at h1_ker

/-- **Homogeneous Quadric Common-Zero Theorem (Arbitrary `d ≥ 1`)**:
    Any `ℂ`-subspace `V₂ ⊆ ℂ[X_0, ..., X_{d-1}]_2` of homogeneous degree-2 polynomials with
    `finrank ℂ V₂ < d` admits a nonzero common zero `u ∈ ℂ^d \ {0}`! -/
theorem exists_common_zero_of_finrank_lt {d : ℕ}
    (V₂ : Submodule ℂ (MvPolynomial (Fin d) ℂ))
    (hdeg2 : ∀ q ∈ V₂, q.IsHomogeneous 2)
    (hdim : Module.finrank ℂ V₂ < d) :
    ∃ u : Fin d → ℂ, u ≠ 0 ∧ ∀ q ∈ V₂, MvPolynomial.eval u q = 0 := by
  classical
  by_contra hno
  push Not at hno
  have hzero : ∀ u : Fin d → ℂ, (∀ q ∈ V₂, MvPolynomial.eval u q = 0) → u = 0 := by
    intro u hu
    by_contra hu_ne
    obtain ⟨q, hq_mem, hq_ne⟩ := hno u hu_ne
    exact hq_ne (hu q hq_mem)
  obtain ⟨rs, hlen, hrs_mem, hreg⟩ := exists_homogeneous_deg2_isRegular V₂ hdeg2 hzero
  have hrs_deg : ∀ q ∈ rs, q.IsHomogeneous 2 := fun q hq => hdeg2 q (hrs_mem q hq)
  have hli_S := isRegular_deg2_linearIndependent rs hrs_deg hreg
  -- Lift linear independence into `V₂`!
  let v : Fin rs.length → V₂ := fun i => ⟨rs[i.val], hrs_mem _ (List.getElem_mem i.isLt)⟩
  have hli_V : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff] at hli_S ⊢
    intro c hc
    apply hli_S c
    have hval := congr_arg Subtype.val hc
    simpa [v] using hval
  have hfin : FiniteDimensional ℂ V₂ := by
    have hle : V₂ ≤ MvPolynomial.homogeneousSubmodule (Fin d) ℂ 2 := fun q hq =>
      (MvPolynomial.mem_homogeneousSubmodule 2 q).mpr (hdeg2 q hq)
    have : FiniteDimensional ℂ (MvPolynomial.homogeneousSubmodule (Fin d) ℂ 2) :=
      Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin d) ℂ 2)
    let e : V₂ →ₗ[ℂ] MvPolynomial.homogeneousSubmodule (Fin d) ℂ 2 :=
      Submodule.inclusion hle
    exact Module.Finite.of_injective e (Submodule.inclusion_injective hle)
  have hcard_le : rs.length ≤ Module.finrank ℂ V₂ := by
    simpa [Fintype.card_fin] using hli_V.fintype_card_le_finrank
  omega

/-- **Low Symmetric-Rank Product-State Existence (All `d ≥ 1`, Arbitrary Interactions)**:
    For ANY `h : TwoQuditOp d` (no symmetry or PSD assumption needed!) with
    `finrank ℂ (symQuadSpace h) < d` (in particular, whenever `rank(h) = finrank ℂ (rowSpaceQ h) < d`),
    there exists a nonzero single-qudit vector `u : Qudit d` with `|u⟩ ⊗ |u⟩ ∈ ker h`! -/
theorem exists_prodState_of_symRank_lt {d : ℕ} (h : TwoQuditOp d)
    (hdim : Module.finrank ℂ (symQuadSpace h) < d) :
    ∃ u : Qudit d, u ≠ 0 ∧ tensorVecQ u u ∈ opKerQ h := by
  obtain ⟨u, hu_ne, hu_zero⟩ :=
    exists_common_zero_of_finrank_lt (symQuadSpace h) (symQuadSpace_isHomogeneous h) hdim
  refine ⟨u, hu_ne, ?_⟩
  rw [mem_opKerQ_iff_forall_rowSpaceQ]
  intro r hr
  have hq := hu_zero (quadPoly r) ⟨r, hr, rfl⟩
  rwa [eval_quadPoly] at hq

/-- **Universal All-4-Geometry Frustration-Freeness for Low-Rank Interactions (All `d ≥ 1`)**:
    Every two-qudit interaction `h : TwoQuditOp d` with `finrank ℂ (rowSpaceQ h) < d`
    (or more generally `finrank ℂ (symQuadSpace h) < d`) is frustration-free at EVERY size
    across ALL FOUR lattice geometries:
    1D open (`∀ L`), 1D periodic (`∀ L ≥ 2`), 2D open (`∀ L`), and 2D periodic (`∀ L ≥ 2`)! -/
theorem low_rank_ff_all_geometries {d : ℕ} (h : TwoQuditOp d)
    (hdim : Module.finrank ℂ (symQuadSpace h) < d) :
    (∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∀ L : ℕ, 2 ≤ L → IsFF1DPeriodicQ h L) ∧
    (∀ L : ℕ, IsFF2DOpenQ h h L) ∧
    (∀ L : ℕ, 2 ≤ L → IsFF2DPeriodicQ h h L) :=
  prodStateQ_ff_all_geometries h (exists_prodState_of_symRank_lt h hdim)

/-- Corollary in terms of ordinary matrix rank `finrank ℂ (rowSpaceQ h) < d`. -/
theorem low_rowRank_ff_all_geometries {d : ℕ} (h : TwoQuditOp d)
    (hrank : Module.finrank ℂ (rowSpaceQ h) < d) :
    (∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∀ L : ℕ, 2 ≤ L → IsFF1DPeriodicQ h L) ∧
    (∀ L : ℕ, IsFF2DOpenQ h h L) ∧
    (∀ L : ℕ, 2 ≤ L → IsFF2DPeriodicQ h h L) :=
  low_rank_ff_all_geometries h (lt_of_le_of_lt (symQuadSpace_finrank_le_rowSpace h) hrank)

/-- **Anisotropic 2D Universality for Low Combined Symmetric Rank (All `d ≥ 1`)**:
    For ANY pair of horizontal/vertical interactions `(hH, hV)` with
    `finrank ℂ (rowSpaceQ hH) + finrank ℂ (rowSpaceQ hV) < d`, there exists a common nonzero
    single-qudit vector `u : Qudit d` with `|u⟩ ⊗ |u⟩ ∈ ker hH ∩ ker hV`, so `(hH, hV)` is
    2D open FF for EVERY `L` and 2D periodic FF for EVERY `L ≥ 2`! -/
theorem low_rank_2d_anisotropic_ff {d : ℕ} (hH hV : TwoQuditOp d)
    (hrank : Module.finrank ℂ (rowSpaceQ hH) + Module.finrank ℂ (rowSpaceQ hV) < d) :
    (∃ u : Qudit d, u ≠ 0 ∧ tensorVecQ u u ∈ opKerQ hH ∧ tensorVecQ u u ∈ opKerQ hV) ∧
    (∀ L : ℕ, IsFF2DOpenQ hH hV L) ∧
    (∀ L : ℕ, 2 ≤ L → IsFF2DPeriodicQ hH hV L) := by
  let V₂ := symQuadSpace hH ⊔ symQuadSpace hV
  have hdeg2 : ∀ q ∈ V₂, q.IsHomogeneous 2 := by
    intro q hq
    rw [Submodule.mem_sup] at hq
    rcases hq with ⟨q₁, hq₁, q₂, hq₂, rfl⟩
    exact (symQuadSpace_isHomogeneous hH q₁ hq₁).add (symQuadSpace_isHomogeneous hV q₂ hq₂)
  have hfin_sym : ∀ h : TwoQuditOp d, FiniteDimensional ℂ (symQuadSpace h) := fun h => by
    have hle : symQuadSpace h ≤ MvPolynomial.homogeneousSubmodule (Fin d) ℂ 2 := fun q hq =>
      (MvPolynomial.mem_homogeneousSubmodule 2 q).mpr (symQuadSpace_isHomogeneous h q hq)
    have : FiniteDimensional ℂ (MvPolynomial.homogeneousSubmodule (Fin d) ℂ 2) :=
      Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin d) ℂ 2)
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have : FiniteDimensional ℂ (symQuadSpace hH) := hfin_sym hH
  have : FiniteDimensional ℂ (symQuadSpace hV) := hfin_sym hV
  have hdim_sup : Module.finrank ℂ V₂ < d := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (symQuadSpace hH) (symQuadSpace hV)
    have h2 := symQuadSpace_finrank_le_rowSpace hH
    have h3 := symQuadSpace_finrank_le_rowSpace hV
    dsimp only [V₂]
    omega
  obtain ⟨u, hu_ne, hu_zero⟩ := exists_common_zero_of_finrank_lt V₂ hdeg2 hdim_sup
  have huH : tensorVecQ u u ∈ opKerQ hH := by
    rw [mem_opKerQ_iff_forall_rowSpaceQ]
    intro r hr
    have := hu_zero (quadPoly r) (Submodule.mem_sup_left ⟨r, hr, rfl⟩)
    rwa [eval_quadPoly] at this
  have huV : tensorVecQ u u ∈ opKerQ hV := by
    rw [mem_opKerQ_iff_forall_rowSpaceQ]
    intro r hr
    have := hu_zero (quadPoly r) (Submodule.mem_sup_right ⟨r, hr, rfl⟩)
    rwa [eval_quadPoly] at this
  refine ⟨⟨u, hu_ne, huH, huV⟩, fun L => ?_, fun L hL2 => ?_⟩
  · refine ⟨prodStateQ (fun _ : Fin L × Fin L => u), prodStateQ_const_ne_zero hu_ne, fun r c hc => ?_, fun r c hr => ?_⟩
    · exact prodStateQ_satisfies_edge huH (by intro e; have := congr_arg (fun p : Fin L × Fin L => p.2.val) e; simp at this)
    · exact prodStateQ_satisfies_edge huV (by intro e; have := congr_arg (fun p : Fin L × Fin L => p.1.val) e; simp at this)
  · refine ⟨prodStateQ (fun _ : Fin L × Fin L => u), prodStateQ_const_ne_zero hu_ne, fun r c => ?_, fun r c => ?_⟩
    · refine prodStateQ_satisfies_edge huH ?_
      intro e; have hv := congr_arg (fun p : Fin L × Fin L => p.2.val) e; dsimp at hv
      by_cases hlt : c.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have : c.val + 1 = L := by omega
        rw [this, Nat.mod_self] at hv; omega
    · refine prodStateQ_satisfies_edge huV ?_
      intro e; have hv := congr_arg (fun p : Fin L × Fin L => p.1.val) e; dsimp at hv
      by_cases hlt : r.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have : r.val + 1 = L := by omega
        rw [this, Nat.mod_self] at hv; omega

/-- **Exact Sharpness of the `rank(h) < d` Product-State Threshold (All `d ≥ 1`)**:
    The PSD rank-`d` diagonal projector `diagSameOp d := ∑ i : Fin d, |i,i⟩⟨i,i|` has
    `finrank ℂ (rowSpaceQ (diagSameOp d)) = d` and NO nonzero product state `|u⟩ ⊗ |u⟩ ∈ ker`. -/
noncomputable def diagSameOp (d : ℕ) : TwoQuditOp d :=
  ∑ i : Fin d, rankOneOpQ (Pi.single (i, i) (1 : ℂ))

theorem low_rank_product_sharp (d : ℕ) :
    (diagSameOp d).PosSemidef ∧
    Module.finrank ℂ (rowSpaceQ (diagSameOp d)) = d ∧
    (∀ u : Qudit d, tensorVecQ u u ∈ opKerQ (diagSameOp d) → u = 0) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · have hgen : ∀ s : Finset (Fin d), (∑ i ∈ s, rankOneOpQ (Pi.single (i, i) (1 : ℂ))).PosSemidef := by
      intro s
      induction s using Finset.induction with
      | empty => simpa using (Matrix.PosSemidef.zero : (0 : TwoQuditOp d).PosSemidef)
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (posSemidef_rankOneOpQ _).add ih
    exact hgen Finset.univ
  · -- Show `rowSpaceQ (diagSameOp d)` has basis `{ Pi.single (i, i) 1 | i : Fin d }`!
    let b : Fin d → rowSpaceQ (diagSameOp d) := fun i =>
      ⟨Pi.single (i, i) (1 : ℂ), by
        refine ⟨Pi.single (i, i) (1 : ℂ), ?_⟩
        ext ⟨a, b⟩
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.vecMul, diagSameOp,
          rankOneOpQ, dotProduct, Matrix.sum_apply, Matrix.of_apply, Pi.single_apply,
          Prod.mk.injEq]
        rw [Finset.sum_eq_single (i, i)]
        · rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [hji.symm]
          · intro hm; exact absurd (Finset.mem_univ i) hm
        · intro p _ hp; simp [hp]
        · intro hm; exact absurd (Finset.mem_univ (i, i)) hm⟩
    have hli : LinearIndependent ℂ b := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hval := congr_arg (fun x : rowSpaceQ (diagSameOp d) => x.val (i, i)) hc
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
        Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, b, Pi.single_apply, smul_eq_mul] at hval
      rw [Finset.sum_eq_single i] at hval
      · simpa using hval
      · intro j _ hji; simp [hji.symm]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    have hspan : ⊤ ≤ Submodule.span ℂ (Set.range b) := by
      intro ⟨r, hr⟩ _
      rcases hr with ⟨v, rfl⟩
      have hvec : (diagSameOp d)ᵀ.mulVecLin v = ∑ i : Fin d, v (i, i) • (b i).val := by
        ext ⟨a, b'⟩
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.vecMul, diagSameOp,
          rankOneOpQ, dotProduct, Matrix.sum_apply, Matrix.of_apply, Finset.sum_apply,
          Pi.smul_apply, Pi.single_apply, smul_eq_mul, b]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single (i, i)]
        · simp [mul_comm]
        · intro p _ hp; simp [hp]
        · intro hm; exact absurd (Finset.mem_univ (i, i)) hm
      have hsub : (⟨(diagSameOp d)ᵀ.mulVecLin v, ⟨v, rfl⟩⟩ : rowSpaceQ (diagSameOp d)) =
          ∑ i : Fin d, v (i, i) • b i := by
        apply Subtype.ext; simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, hvec]
      rw [hsub]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    let B := Module.Basis.mk hli hspan
    simpa [Fintype.card_fin] using Module.finrank_eq_card_basis B
  · intro u hu
    rw [diagSameOp, mem_opKerQ_sum_rankOne] at hu
    ext i
    have hi := hu i
    rw [star_single_dot] at hi
    exact mul_self_eq_zero.mp hi

end PU2
