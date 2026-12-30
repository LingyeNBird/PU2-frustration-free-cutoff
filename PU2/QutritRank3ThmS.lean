module

public import PU2.QutritRank3BranchCuts
public import PU2.QutritRank3HighG3
public import PU2.QutritBounds

@[expose] public section


/-!
# Theorem S in all branching patterns

In a finite rank-three system at cubic dimension ten, the fourth
dimension is fourteen, the fifth is at least sixteen, and the sixth
is at least three times the fifth minus thirty-six. This includes the
cases with binary branches on both sides. We also locate the existing
positive semidefinite length-fourteen example on this stratum.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

theorem Square.bounds (A : Square h z) : SquareBounds h := by
  by_cases he : Extra h z
  · exact A.extra_bounds he
  exact (OnlySquare.mk A he).bounds

lemma Square.full_of_extra (A : Square h z) (he : Extra h z) :
    Module.finrank ℂ (D h 4 z) = 8 := by
  obtain ⟨_,_,P⟩ := A.extra_normal he
  exact P.table.full_iff.mp P.full

lemma Square.full_of_both (A : Square h z) (hs : ¬ SimpleOut h z) (hp : ¬ SimpleIn h z) :
    Module.finrank ℂ (D h 4 z) = 8 := by
  by_cases he : Extra h z
  · exact A.full_of_extra he
  obtain ⟨_,_,_,D⟩ := (OnlySquare.mk A he).normal hs hp
  exact D.table.full_iff.mp D.full

theorem Square.exact_side (A : Square h z) :
    Module.finrank ℂ (D h 4 z) = 8 ∨ Module.finrank ℂ (D (revOp h) 4 z) = 8 := by
  by_cases hs : SimpleOut h z
  · exact Or.inl (A.simple_out hs).1
  by_cases hp : SimpleIn h z
  · exact Or.inr (A.reverse.simple_out (simpleOut_rev.mpr hp)).1
  exact Or.inl (A.full_of_both hs hp)

lemma Square.cut_rank (A : Square h z) (hd : Module.finrank ℂ (D h 4 z) = 8) :
    Module.finrank ℂ (LinearMap.range (cut h 3 z)) = 6 := by
  have he := cut_rank_nullity h 3 z
  change _ + Module.finrank ℂ (D h 4 z) = hilb h 4 at he
  rw [hd,A.bounds.g4] at he
  omega

theorem Square.z_range (A : Square h z) (hd : Module.finrank ℂ (D h 4 z) = 8) :
    LinearMap.range (cut h 3 z) = D h 3 z :=
  Submodule.eq_of_le_of_finrank_eq (A.vanish.range (by decide)) ((A.cut_rank hd).trans A.D3.symm)

lemma Square.z_range_two (A : Square h z) :
    LinearMap.range (cut h 2 z) = D h 2 z := by
  apply Submodule.eq_of_le_of_finrank_eq (A.vanish.range (by decide))
  have he := cut_rank_nullity h 2 z
  change _ + Module.finrank ℂ (D h 3 z) = hilb h 3 at he
  rw [A.D3,A.g3] at he
  rw [A.D2]
  omega

lemma Square.D5_lower (A : Square h z) : 8 ≤ Module.finrank ℂ (D h 5 z) := by
  have he := A.restricted_lower 3
  simp only [Nat.reduceAdd,A.g3,A.bounds.g4] at he
  omega

theorem FinCase.ten_bounds (F : FinCase h) (hg : hilb h 3 = 10) : SquareBounds h := by
  obtain ⟨_,A⟩ := F.ten_square hg
  exact A.bounds

end
end QR3

open scoped ComplexOrder

/-- Theorem S and its degree-five and degree-six consequences. -/
theorem qutrit_rank_three_theorem_S (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 6)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 10)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    Module.finrank ℂ (GroundSpace1DOpenQ h 4) = 14 ∧
    16 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 5) ∧
    12 ≤ 3 * Module.finrank ℂ (GroundSpace1DOpenQ h 5) - 36 ∧
    3 * Module.finrank ℂ (GroundSpace1DOpenQ h 5) - 36 ≤
      Module.finrank ℂ (GroundSpace1DOpenQ h 6) := by
  have H := (QR3.FinCase.mk hk hn).ten_bounds hg
  exact ⟨H.g4,H.g5,H.g6'⟩

theorem qutrit_dimK_six_g3_ten_g4_eq_fourteen (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 6)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 10)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    Module.finrank ℂ (GroundSpace1DOpenQ h 4) = 14 :=
  (qutrit_rank_three_theorem_S h hk hg hn).1

theorem qutrit_rank_three_theorem_S_quadAlg (h : TwoQuditOp 3)
    (hr : Module.finrank ℂ (rowSpaceQ h) = 3)
    (hg : Module.finrank ℂ (QuadAlg (rowSpaceQ h) 3) = 10)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    Module.finrank ℂ (QuadAlg (rowSpaceQ h) 4) = 14 ∧
    16 ≤ Module.finrank ℂ (QuadAlg (rowSpaceQ h) 5) ∧
    3 * Module.finrank ℂ (QuadAlg (rowSpaceQ h) 5) ≤
      36 + Module.finrank ℂ (QuadAlg (rowSpaceQ h) 6) ∧
    12 ≤ Module.finrank ℂ (QuadAlg (rowSpaceQ h) 6) := by
  have F : QR3.FinCase h := ⟨(qutrit_rank_three_iff_dimK_six h).mp hr,hn⟩
  have H := F.ten_bounds ((QR3.hilb_alg h 3).trans hg)
  rw [← QR3.hilb_alg,← QR3.hilb_alg,← QR3.hilb_alg]
  exact ⟨H.g4,H.g5,H.g6,H.twelve⟩

namespace QR3.OpenFourteen
open QBranch QBoundary
noncomputable section

def equations : Pair →ₗ[ℂ] V where
  toFun M := ![M (2,2),M (1,0)-M (0,2),M (1,1)+M (0,1)-M (0,0)+M (0,2)+M (2,1)]
  map_add' M N := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' c M := by
    funext i
    fin_cases i <;> simp <;> ring

lemma onto : Function.Surjective equations := by
  intro x
  refine ⟨fun p => if p = (2,2) then x 0 else if p = (1,0) then x 1 else
    if p = (1,1) then x 2 else 0,?_⟩
  funext i
  fin_cases i <;> simp [equations]

lemma ker_eq : LinearMap.ker equations = opKerQ hQutritOpen := by
  ext M
  rw [LinearMap.mem_ker,mem_opKerQ_hQutritOpen_iff]
  constructor
  · intro he
    exact ⟨congrFun he 0,congrFun he 1,congrFun he 2⟩
  · rintro ⟨h₁,h₂,h₃⟩
    funext i
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃

theorem dimension : Module.finrank ℂ (opKerQ hQutritOpen) = 6 := by
  have e := LinearMap.finrank_range_add_finrank_ker equations
  have h₁ : Module.finrank ℂ V = 3 := Module.finrank_fin_fun ℂ
  have h₂ : Module.finrank ℂ Pair = 9 := by
    rw [Module.finrank_pi_fintype]
    simp
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,h₁,h₂,ker_eq] at e
  exact Nat.add_left_cancel (show 3 + Module.finrank ℂ (opKerQ hQutritOpen) = 3 + 6 from e)

theorem finite : FinCase hQutritOpen := ⟨dimension,fun hh => not_isFF1DOpenQ_hQutritOpen_14 (hh 14)⟩

theorem square : Square hQutritOpen (unitV 2) := by
  have hz : ev (unitV 2) (unitV 2) = 1 := by rw [unit_eval]; simp [unitV]
  apply finite.from_square (Pencil.nonzero_ev (hz.trans_ne one_ne_zero))
  rw [qutrit_row_iff_annihilates]
  intro M hm
  rw [← QSkew.val₂_sum,QSkew.val₂,row_coordinate,unit_eval]
  exact ((mem_opKerQ_hQutritOpen_iff M).mp hm).1

theorem cubic : Module.finrank ℂ (GroundSpace1DOpenQ hQutritOpen 3) = 10 := square.ten

theorem quartic : Module.finrank ℂ (GroundSpace1DOpenQ hQutritOpen 4) = 14 := square.bounds.g4

end
end QR3.OpenFourteen

theorem qutrit_rank_three_g3_ten_1d_open_lower_fourteen :
    ∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (opKerQ h) = 6 ∧
      Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 10 ∧
      Module.finrank ℂ (GroundSpace1DOpenQ h 4) = 14 ∧
      IsFF1DOpenQ h 13 ∧ ¬ IsFF1DOpenQ h 14 :=
  ⟨hQutritOpen,hQutritOpen_posSemidef,QR3.OpenFourteen.dimension,QR3.OpenFourteen.cubic,
    QR3.OpenFourteen.quartic,isFF1DOpenQ_hQutritOpen_13,not_isFF1DOpenQ_hQutritOpen_14⟩

end PU2
