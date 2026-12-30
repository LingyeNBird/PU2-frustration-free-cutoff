module

public import PU2.QutritRank3G10TransitionMove
public import PU2.QutritRank3G10Plateau

@[expose] public section


/-!
# Theorem C for the unbranched square stratum

The two-state transition rule and the terminal obstruction are
combined with the three-letter inverse. Either orientation of the
fifth boundary gives the same fourteen-site test.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module

/-- Joint numerical form of the plateau test. In particular the two
budgets at degrees six and seven are included. -/
theorem plain_budget (A : Square h z) (hp : NoPred h) (hs : NoSucc h)
    (hm : 2 ≤ m) (hl : m ≤ 7) (hd : dim h m = 0) (ht : hilb h m + 3*m ≤ 38) :
    ¬ IsFF1DOpenQ h 14 := by
  intro hf
  obtain ⟨N,hn,H⟩ := A.base.last_ge hf
  have R : Run h m m N := ⟨A.base,hp,H,hn,hm,le_rfl,by omega,hd,by omega,
    fun _ _ _ _ => Band.regular_of_unique hs _⟩
  exact R.no_plain A hs (by omega)

theorem plain_seven (A : Square h z) (hp : NoPred h) (hs : NoSucc h)
    (hd : dim h 7 = 0) (ht : hilb h 7 ≤ 17) : ¬ IsFF1DOpenQ h 14 :=
  plain_budget A hp hs (by decide) le_rfl hd (by omega)

theorem plain_six (A : Square h z) (hp : NoPred h) (hs : NoSucc h)
    (hd : dim h 6 = 0) (ht : hilb h 6 ≤ 16) : ¬ IsFF1DOpenQ h 14 :=
  plain_budget A hp hs (by decide) (by decide) hd (by omega)

theorem plain_five (A : Square h z) (hp : NoPred h) (hs : NoSucc h)
    (hd : dim h 5 ≤ 2) : ¬ IsFF1DOpenQ h 14 := by
  obtain ⟨_,_,_,hz,_,hh⟩ := Move3.seven A hp hd
  exact plain_seven A hp hs hz hh

theorem plain_either (A : Square h z) (hp : NoPred h) (hs : NoSucc h)
    (hd : dim h 5 ≤ 2 ∨ dim (revOp h) 5 ≤ 2) : ¬ IsFF1DOpenQ h 14 := by
  rcases hd with h₁ | h₂
  · exact plain_five A hp hs h₁
  exact fun hf => plain_five A.reverse ((noPred_rev _).mpr hs) ((noSucc_rev _).mpr hp)
    h₂ ((isFF1DOpenQ_revOp_iff _ _).mpr hf)

/-- Theorem C. Here the fifth boundary dimension is the minimum
over single-site covectors, with no nondegeneracy condition. -/
theorem theorem_C (h : TwoQuditOp 3) (hk : finrank ℂ (opKerQ h) = 6)
    (hg : finrank ℂ (GroundSpace1DOpenQ h 3) = 10) (hp : NoPred h) (hs : NoSucc h)
    (hd : dim h 5 ≤ 2 ∨ dim (revOp h) 5 ≤ 2)
    (hf : IsFF1DOpenQ h 14) : ∀ L, IsFF1DOpenQ h L := by
  by_contra hn
  obtain ⟨z,A⟩ := (FinCase.mk hk hn).ten_square hg
  exact plain_either A hp hs hd hf

/-- The only boundary profile at degree five left by Theorem C. -/
theorem remaining_five (A : Square h z) (hp : NoPred h) (hs : NoSucc h)
    (hf : IsFF1DOpenQ h 14) : dim h 5 = 3 ∧ dim (revOp h) 5 = 3 := by
  have h₁ := (Move3.first_bounds A hp).2.1
  have h₂ := (Move3.first_bounds A.reverse ((noPred_rev _).mpr hs)).2.1
  have h₃ : ¬ (dim h 5 ≤ 2 ∨ dim (revOp h) 5 ≤ 2) := fun h => plain_either A hp hs h hf
  omega


end
end G10
end QR3
end PU2
