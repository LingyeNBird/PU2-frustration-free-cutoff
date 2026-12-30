module

public import PU2.QutritRank4Boundary
public import PU2.QutritNewBounds

@[expose] public section


/-!
# Exact rank-four open cutoff for qutrits

The upper bound uses only the kernel. Sharpness uses the positive
semidefinite interaction hQutritRank4Open. We identify the cubic
stratum of that witness using three independent dual cubics. We also
state the minimum-length formulation for all qutrit ranks at least
four and the equivalent homogeneous-algebra test.
-/

namespace PU2
open scoped BigOperators Matrix ComplexOrder
open QBranch

/-- Every five-dimensional two-qutrit kernel admitting an eight-site
open word admits open words at every length. -/
theorem qutrit_rank_four_1d_open_cutoff_upper (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 5) (hf : IsFF1DOpenQ h 8) :
    ∀ L : ℕ, IsFF1DOpenQ h L :=
  (QBoundary.iff_eight h hk).mpr hf

lemma qutrit_rank_four_iff_dimK_five (h : TwoQuditOp 3) :
    Module.finrank ℂ (rowSpaceQ h) = 4 ↔ Module.finrank ℂ (opKerQ h) = 5 := by
  have he := finrank_opKerQ_add_rowSpaceQ h
  omega

theorem qutrit_rank_ge_four_1d_open_cutoff_upper (h : TwoQuditOp 3)
    (hr : 4 ≤ Module.finrank ℂ (rowSpaceQ h)) (hf : IsFF1DOpenQ h 8) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  by_cases he : Module.finrank ℂ (rowSpaceQ h) = 4
  · exact qutrit_rank_four_1d_open_cutoff_upper h ((qutrit_rank_four_iff_dimK_five h).mp he) hf
  have hh := finrank_opKerQ_add_rowSpaceQ h
  have hk := Submodule.finrank_mono (subKernelPQ_le_opKerQ h 0 0)
  exact subKernelPQ_dim_le_four_ff h 0 0 (by omega) (isFF1DOpenQ_mono (by decide) hf)

/-- The sharp universal bound with a positive semidefinite lower example. -/
theorem qutrit_rank_four_1d_open_cutoff_exact :
    (∀ h : TwoQuditOp 3, Module.finrank ℂ (opKerQ h) = 5 →
      IsFF1DOpenQ h 8 → ∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (opKerQ h) = 5 ∧
      IsFF1DOpenQ h 7 ∧ ¬ IsFF1DOpenQ h 8) := by
  obtain ⟨h,hps,hr,h₇,h₈⟩ := qutrit_rank_four_1d_open_lower_8
  exact ⟨qutrit_rank_four_1d_open_cutoff_upper,
    h,hps,(qutrit_rank_four_iff_dimK_five h).mp hr,h₇,h₈⟩

/-- Row-rank formulation, including the higher-rank cases. -/
theorem qutrit_rank_ge_four_1d_open_cutoff_exact :
    (∀ h : TwoQuditOp 3, 4 ≤ Module.finrank ℂ (rowSpaceQ h) →
      IsFF1DOpenQ h 8 → ∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (rowSpaceQ h) = 4 ∧
      IsFF1DOpenQ h 7 ∧ ¬ IsFF1DOpenQ h 8) :=
  ⟨qutrit_rank_ge_four_1d_open_cutoff_upper,qutrit_rank_four_1d_open_lower_8⟩

/-- Minimality over all interactions of row rank four. -/
theorem qutrit_rank_four_1d_open_least :
    IsLeast {n : ℕ | ∀ h : TwoQuditOp 3, Module.finrank ℂ (rowSpaceQ h) = 4 →
      IsFF1DOpenQ h n → ∀ L, IsFF1DOpenQ h L} 8 := by
  constructor
  · exact fun h hr => qutrit_rank_ge_four_1d_open_cutoff_upper h hr.ge
  · intro n hn
    by_contra! he
    obtain ⟨h,_,hr,h₇,h₈⟩ := qutrit_rank_four_1d_open_lower_8
    exact h₈ (hn h hr (isFF1DOpenQ_mono (by omega) h₇) 8)

/-- The same minimum if the quantified class is restricted to PSD operators. -/
theorem qutrit_rank_four_1d_open_least_psd :
    IsLeast {n : ℕ | ∀ h : TwoQuditOp 3, h.PosSemidef →
      Module.finrank ℂ (rowSpaceQ h) = 4 → IsFF1DOpenQ h n →
      ∀ L, IsFF1DOpenQ h L} 8 := by
  constructor
  · exact fun h _ hr => qutrit_rank_ge_four_1d_open_cutoff_upper h hr.ge
  · intro n hn
    by_contra! he
    obtain ⟨h,hps,hr,h₇,h₈⟩ := qutrit_rank_four_1d_open_lower_8
    exact h₈ (hn h hps hr (isFF1DOpenQ_mono (by omega) h₇) 8)

theorem qutrit_rank_four_quadAlg_cutoff (h : TwoQuditOp 3)
    (hr : Module.finrank ℂ (rowSpaceQ h) = 4) :
    0 < Module.finrank ℂ (QuadAlg (rowSpaceQ h) 8) ↔
      ∀ n, 0 < Module.finrank ℂ (QuadAlg (rowSpaceQ h) n) := by
  simp only [← isFF1DOpenQ_iff_finrank_quadAlg_pos]
  exact (QBoundary.iff_eight h ((qutrit_rank_four_iff_dimK_five h).mp hr)).symm

/-- The annihilator of the dual kernel uses the original, bilinear
row-space convention, including for non-Hermitian operators. -/
theorem qutrit_dual_rowSpace (h : TwoQuditOp 3) :
    rowSpaceQ (koszulDualOp h) = opKerQ h := by
  apply Submodule.eq_of_le_of_finrank_eq
  · intro M hm
    rw [mem_opKerQ_iff_forall_rowSpaceQ]
    intro r hr
    rw [dotProduct_comm]
    have hu : r ∈ opKerQ (koszulDualOp h) := by rwa [opKerQ_koszulDualOp]
    exact (mem_opKerQ_iff_forall_rowSpaceQ _ _).mp hu _ hm
  · have he := finrank_opKerQ_add_rowSpaceQ h
    have hd := finrank_opKerQ_add_rowSpaceQ (koszulDualOp h)
    rw [opKerQ_koszulDualOp] at hd
    omega

theorem qutrit_row_iff_annihilates (h : TwoQuditOp 3) (r : TwoQudit 3) :
    r ∈ rowSpaceQ h ↔ ∀ M ∈ opKerQ h, r ⬝ᵥ M = 0 := by
  rw [← opKerQ_koszulDualOp,mem_opKerQ_iff_forall_rowSpaceQ,qutrit_dual_rowSpace]
  exact forall_congr' fun M => forall_congr' fun _ => by rw [dotProduct_comm]

namespace QRecord
noncomputable section

variable {d n : ℕ}

/-- Convert a product-path certificate to the canonical open ground space. -/
lemma path_ground {h : TwoQuditOp d} (p : QBranch.Path h n) :
    prodStateQ p.v ∈ GroundSpace1DOpenQ h n := by
  intro i hi
  have hne : i ≠ (⟨i.val+1,hi⟩ : Fin n) := by
    intro he
    have := congrArg Fin.val he
    simp at this
  rw [applyTwoSiteQ_eq_zero_iff h hne]
  intro s
  rw [sliceQ_prodStateQ _ hne]
  exact Submodule.smul_mem _ _ (p.edge i hi)

lemma path_ff {h : TwoQuditOp d} (p : QBranch.Path h n) : IsFF1DOpenQ h n :=
  ⟨_,prodStateQ_ne_zero p.nz,path_ground p⟩

def triple (x y z : V) : QState 3 (Fin 3) :=
  fun t => x (t 0) * y (t 1) * z (t 2)

lemma triple_mem {h : TwoQuditOp 3} {x y z : V}
    (h₁ : tensorVecQ x y ∈ opKerQ h) (h₂ : tensorVecQ y z ∈ opKerQ h) :
    triple x y z ∈ GroundSpace1DOpenQ h 3 := by
  apply QFront.ground_of_firstPair
  · intro i
    apply QFront.ground_of_firstPair
    · intro j k hk
      omega
    · intro t
      have he : QFront.firstPair (QEnd.front (triple x y z) i) t =
          x i • tensorVecQ y z := by
        ext p
        change x i * y p.1 * z p.2 = x i * (y p.1 * z p.2)
        ring
      exact he.symm ▸ Submodule.smul_mem _ _ h₂
  · intro t
    have he : QFront.firstPair (triple x y z) t = z (t 0) • tensorVecQ x y := by
      ext p
      change x p.1 * y p.2 * z (t 0) = z (t 0) * (x p.1 * y p.2)
      ring
    exact he.symm ▸ Submodule.smul_mem _ _ h₁

lemma triple_independent {A B C : QState 3 (Fin 3)}
    (h₁ : ∀ x y z : ℂ, x • A + y • B + z • C = 0 → x = 0 ∧ y = 0 ∧ z = 0) :
    LinearIndependent ℂ ![A,B,C] := by
  rw [Fintype.linearIndependent_iff]
  intro f hf
  rw [Fin.sum_univ_three] at hf
  obtain ⟨ha,hb,hc⟩ := h₁ _ _ _ hf
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

namespace EightA

abbrev op := hQutritRank4Open
def x : V := ![1,0,0]
def y : V := ![0,1,0]
def z : V := ![0,0,1]
def f : V := ![1,1,-1]
def g : V := ![1,0,1]

lemma r₀ : tensorVecQ x x ∈ opKerQ (koszulDualOp op) := by
  rw [opKerQ_koszulDualOp,qutrit_row_iff_annihilates]
  intro M hm
  have hh := (mem_opKerQ_hQutritRank4Open_iff M).mp hm
  simpa [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_three,tensorVecQ,x] using hh.1

lemma r₁ : tensorVecQ f y ∈ opKerQ (koszulDualOp op) := by
  rw [opKerQ_koszulDualOp,qutrit_row_iff_annihilates]
  intro M hm
  have hh := (mem_opKerQ_hQutritRank4Open_iff M).mp hm
  simp [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_three,tensorVecQ,f,y]
  linear_combination hh.2.1

lemma r₂ : tensorVecQ y z ∈ opKerQ (koszulDualOp op) := by
  rw [opKerQ_koszulDualOp,qutrit_row_iff_annihilates]
  intro M hm
  have hh := (mem_opKerQ_hQutritRank4Open_iff M).mp hm
  simpa [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_three,tensorVecQ,y,z] using hh.2.2.1

lemma r₃ : tensorVecQ z g ∈ opKerQ (koszulDualOp op) := by
  rw [opKerQ_koszulDualOp,qutrit_row_iff_annihilates]
  intro M hm
  have hh := (mem_opKerQ_hQutritRank4Open_iff M).mp hm
  simp [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_three,tensorVecQ,z,g]
  linear_combination hh.2.2.2

lemma dual_three_li : LinearIndependent ℂ ![triple x x x,triple f y z,triple y z g] := by
  apply triple_independent
  intro a b c he
  have ha := congrFun he ![0,0,0]
  have hb := congrFun he ![0,1,2]
  have hc := congrFun he ![1,2,0]
  simp [triple,x,y,z,f,g] at ha hb hc
  exact ⟨ha,hb,hc⟩

lemma dimK : Module.finrank ℂ (opKerQ op) = 5 :=
  (qutrit_rank_four_iff_dimK_five _).mp finrank_rowSpaceQ_hQutritRank4Open

lemma finite : ¬ ∀ L, IsFF1DOpenQ op L := fun he => not_isFF1DOpenQ_hQutritRank4Open_8 (he 8)

lemma dual_three : Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp op) 3) = 3 := by
  have hl : 3 ≤ Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp op) 3) :=
    rank_of_triple dual_three_li (triple_mem r₀ r₀) (triple_mem r₁ r₂) (triple_mem r₂ r₃)
  have hu := (QBoundary.finite_cubic_range dimK finite).2
  rw [finrank_g3_eq_three_add_dual op dimK] at hu
  omega

theorem cubic : Module.finrank ℂ (GroundSpace1DOpenQ op 3) = 6 := by
  rw [finrank_g3_eq_three_add_dual op dimK,dual_three]

end EightA
end
end QRecord

/-- The established rank-four witness is sharp on the cubic-six stratum. -/
theorem qutrit_rank_four_g3_six_1d_open_lower_eight :
    ∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (opKerQ h) = 5 ∧
      Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 6 ∧
      IsFF1DOpenQ h 7 ∧ ¬ IsFF1DOpenQ h 8 :=
  ⟨_,hQutritRank4Open_posSemidef,QRecord.EightA.dimK,QRecord.EightA.cubic,
    isFF1DOpenQ_hQutritRank4Open_7,not_isFF1DOpenQ_hQutritRank4Open_8⟩

theorem qutrit_rank_four_g3_six_1d_open_cutoff_exact :
    (∀ h : TwoQuditOp 3, Module.finrank ℂ (opKerQ h) = 5 →
      Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 6 →
      IsFF1DOpenQ h 8 → ∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (opKerQ h) = 5 ∧
      Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 6 ∧
      IsFF1DOpenQ h 7 ∧ ¬ IsFF1DOpenQ h 8) :=
  ⟨qutrit_dimK_five_g3_six_1d_open_cutoff_upper,qutrit_rank_four_g3_six_1d_open_lower_eight⟩


namespace QRecord

/-- Test lengths valid for every kernel in a fixed cubic stratum. -/
def CubicTest (k : ℕ) : Set ℕ :=
  {n | ∀ h : TwoQuditOp 3, Module.finrank ℂ (opKerQ h) = 5 →
    Module.finrank ℂ (GroundSpace1DOpenQ h 3) = k →
    IsFF1DOpenQ h n → ∀ L, IsFF1DOpenQ h L}

/-- The lower certificate uses the actual PSD operator, its cubic
rank and both sides of the first failed test. -/
def CubicExample (k n : ℕ) : Prop :=
  ∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (opKerQ h) = 5 ∧
    Module.finrank ℂ (GroundSpace1DOpenQ h 3) = k ∧
      IsFF1DOpenQ h n ∧ ¬ IsFF1DOpenQ h (n+1)

lemma least_of_witness {k n : ℕ} (ht : n+1 ∈ CubicTest k)
    (he : CubicExample k n) : IsLeast (CubicTest k) (n+1) := by
  obtain ⟨h,_,hk,hg,h₁,h₂⟩ := he
  refine ⟨ht,?_⟩
  intro j hj
  by_contra! hlt
  exact h₂ (hj h hk hg (isFF1DOpenQ_mono (by omega) h₁) _)

lemma test_of_cubic (k : ℕ) : min 8 (k+3) ∈ CubicTest k := by
  intro h hk hg hf
  apply QBoundary.test_complete h hk
  rwa [QBoundary.testLength,hg]

lemma high (k : ℕ) (hk : 7 ≤ k) : CubicTest k = Set.univ := by
  apply Set.eq_univ_of_forall
  intro n h he hg _
  exact qutrit_dimK_five_g3_ge_seven_ff h he (hk.trans_eq hg.symm)

lemma least_three : IsLeast (CubicTest 3) 6 :=
  least_of_witness (k := 3) (n := 5) (test_of_cubic 3)
    qutrit_rank_four_g3_three_1d_open_cutoff_exact.2

lemma least_six : IsLeast (CubicTest 6) 8 :=
  least_of_witness (k := 6) (n := 7) (test_of_cubic 6)
    qutrit_rank_four_g3_six_1d_open_lower_eight

theorem witness_restricts_test {k n m : ℕ} (he : CubicExample k n) (hm : m ∈ CubicTest k) :
    n < m := by
  obtain ⟨h,_,hk,hg,h₁,h₂⟩ := he
  by_contra! hle
  exact h₂ (hm h hk hg (isFF1DOpenQ_mono hle h₁) _)

lemma witness_upper {k n : ℕ} (he : CubicExample k n) : n < min 8 (k+3) :=
  witness_restricts_test he (test_of_cubic k)

lemma g3_six_witness : CubicExample 6 7 := qutrit_rank_four_g3_six_1d_open_lower_eight

end QRecord
end PU2
