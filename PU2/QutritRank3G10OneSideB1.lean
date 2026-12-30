module

public import PU2.QutritRank3G10OneSideB1Special
public import PU2.QutritRank3G10OneSideB1Short
public import PU2.QutritRank3G10OneSideB1Zero
public import PU2.QutritRank3G10OneSideB1Height

@[expose] public section


/-!
# The b = 1 chart of (51)

Combine each binary vanishing bound with the height proved in
that same parameter case. The proof needs no assumption on the
number of branching vertices in the opposite orientation.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open QSkew Graded
variable {E : Axes z} {a b c d e p q r i j : ℂ}
namespace BOne
variable (D : BOne h z E d c a b e)
include D


lemma ordinary (hb : b ≠ 0) (he : a+e*b ≠ 0) : ¬ IsFF1DOpenQ h 14 := by
  have ht : ¬ Starts (revOp h) 4 E.a := fun ht => he (D.double hb ht)
  exact branch_cutoff E D.only.sq.base D.branch ht (D.cubic.nine_rev D.forbid hb he) (by decide)

lemma zero_chart (hd : d = 1) (hb : b = 0) : ¬ IsFF1DOpenQ h 14 := by
  subst d b
  by_cases hh : Starts (revOp h) 5 E.a
  · have he := D.zero_long rfl rfl hh
    have hg := D.avoid rfl rfl he
    subst e
    exact branch_cutoff E D.only.sq.base D.branch (D.no_seven (Or.inr rfl))
      (D.cubic.minus7 D.a_ne hg) (by decide)
  apply branch_cutoff E D.only.sq.base D.branch hh (s := 9) _ (by decide)
  by_cases he : a = e
  · subst e
    have hg : 1+a ≠ 0 := fun hg => D.avoid rfl rfl (by linear_combination hg) hg
    exact D.cubic.special9 D.forbid D.a_ne hg
  exact D.cubic.nine D.forbid one_ne_zero (by rw [mul_one]; exact sub_ne_zero.mpr he)

lemma nonzero_chart (hd : d = 1) (hb : b ≠ 0) (ha : a+e*b = 0) : ¬ IsFF1DOpenQ h 14 := by
  subst d
  have hn := D.nonzero D.binary ha
  have hc : e ≠ 0 := fun he => D.a_ne (by rw [he,zero_mul,add_zero] at ha; exact ha)
  have heq : a = -b*e := by linear_combination ha
  subst a
  by_cases h₄ : Starts (revOp h) 4 E.a
  · have he := D.nonzero_long rfl hb h₄
    by_cases h₆ : Starts (revOp h) 6 E.a
    · have hj := (D.six_long (Or.inr rfl) hb h₆).2
      subst e
      exact branch_cutoff E D.only.sq.base D.branch (D.no_seven (Or.inr rfl))
        (D.cubic.diagonal7 hb hn) (by decide)
    exact branch_cutoff E D.only.sq.base D.branch h₆
      (D.cubic.long8 D.forbid hb hc hn he) (by decide)
  have ht : -b*e-e*1 ≠ 0 := by
    rw [show -b*e-e*1 = -(e*(1+b)) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero hc hn)
  exact branch_cutoff E D.only.sq.base D.branch h₄
    (D.cubic.nine D.forbid one_ne_zero ht) (by decide)

theorem cutoff (hd : d = 0 ∨ d = 1) : ¬ IsFF1DOpenQ h 14 := by
  by_cases hb : b = 0
  · have hh := D.y_ne D.binary
    rw [hb,mul_zero,add_zero] at hh
    exact D.zero_chart (hd.resolve_left hh) hb
  by_cases he : a+e*b = 0
  · rcases hd with hd | hd
    · subst d
      have ht : ¬ Starts (revOp h) 6 E.a := fun ht =>
        zero_ne_one (D.six_long (Or.inl rfl) hb ht).1
      exact branch_cutoff E D.only.sq.base D.branch ht (D.zero8 (by rwa [mul_comm b])) (by decide)
    exact D.nonzero_chart hd hb he
  exact D.ordinary hb he

end BOne

theorem Outer.b_one (D : Outer h z E d 1 c p q r) (hd : d = 0 ∨ d = 1) :
    ¬ IsFF1DOpenQ h 14 := by
  obtain ⟨_,_,_,H,_⟩ := to_bone D
  exact H.cutoff hd


end
end G10
end QR3
end PU2
