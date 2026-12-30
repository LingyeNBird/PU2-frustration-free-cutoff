module

public import PU2.QutritRank3G10OneSideB1Path

@[expose] public section


/-!
# The two possible binary parameters on an incoming path

Two distinct nonzero parameters cannot both have two earlier
vertices. Combined with the single step at zero, this gives the
six-edge bound and characterizes equality without a conic count.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

variable {E : Axes z} {a b c d e p q r i j : ℂ}
namespace BOne
variable (D : BOne h z E d c a b e)
include D


lemma nonzero (H : Inbound h E.a (bin E d c i)) (hi : a+e*i = 0) : d+i ≠ 0 := by
  have hh := D.outside E.ax E.az
    (H.step (E.point_ne (Or.inl one_ne_zero)) (D.middle H))
  rw [E.point_y,phi] at hh
  have ht : (d*d+c*a+c*(e+d)*i)/(d+c*i) = d :=
    (div_eq_iff (D.y_ne H)).mpr (by linear_combination c * hi)
  rwa [ht,add_comm] at hh

lemma is_zero (H : Inbound h E.a (bin E d c j)) (hi : a+e*i = 0)
    (he : Earlier h (bin E d c j) (bin E d c i))
    (hs : Starts (revOp h) (n+2) (bin E d c j)) : j = 0 := by
  rcases D.allowed H hs with h | h
  · exact h
  have hn : e ≠ 0 := fun hz => D.a_ne (by rw [hz,zero_mul,add_zero] at hi; exact hi)
  have hij : j = i := mul_left_cancel₀ hn (by linear_combination h - hi)
  rw [hij] at he
  exact (Earlier.irrefl D.only.sq.base (bin_ne _ _ _ _) he).elim

lemma double (hb : b ≠ 0) (ht : Starts (revOp h) 4 E.a) : a+e*b = 0 :=
  (D.allowed D.binary (D.skip (n := 2) ht)).resolve_left hb

lemma six_long (hd : d = 0 ∨ d = 1) (hb : b ≠ 0) (ht : Starts (revOp h) 6 E.a) :
    d = 1 ∧ e = b := by
  have h₁ := D.double hb (starts_mono (by decide) ht)
  obtain ⟨_,j,hj,he,H,hs⟩ := D.step_two D.binary hb (D.skip (n := 4) ht)
  have hz := D.is_zero H h₁ he (n := 0) hs
  subst j
  have hn := D.y_ne H
  rw [mul_zero,add_zero] at hn
  exact ⟨hd.resolve_left hn,mul_right_cancel₀ hb (by linear_combination h₁ + hj)⟩

lemma nonzero_long (hd : d = 1) (hb : b ≠ 0) (ht : Starts (revOp h) 4 E.a) :
    e+1 ≠ 0 := by
  have ha := D.double hb ht
  obtain ⟨hne,j,hj,he,_⟩ := D.step_two D.binary hb (D.skip (n := 2) ht)
  intro hh
  rw [hd] at hj hne
  have hv : j = b := mul_right_cancel₀ hne (by linear_combination hj + ha - b*hh)
  rw [hv] at he
  exact Earlier.irrefl D.only.sq.base D.binary.nx he

lemma zero_next (H : Inbound h E.a (bin E d c 0)) (hd : d = 1) :
    Inbound h E.a (bin E d c a) := H.step (bin_ne _ _ _ _) (D.step_zero hd)

lemma zero_long (hd : d = 1) (hb : b = 0) (ht : Starts (revOp h) 5 E.a) : e = -1 := by
  subst b
  have hs := D.binary.lift (bin_ne _ _ _ _) (D.step_zero hd) (D.skip (n := 3) ht)
  have hh := (D.allowed (D.zero_next D.binary hd) (n := 0) hs).resolve_left D.a_ne
  exact mul_right_cancel₀ D.a_ne (by linear_combination hh)

lemma avoid (hd : d = 1) (hb : b = 0) (he : e = -1) : 1+a ≠ 0 := by
  subst b
  have hh := D.nonzero (D.zero_next D.binary hd) (by rw [he]; ring)
  rwa [hd] at hh

theorem no_seven (hd : d = 0 ∨ d = 1) : ¬ Starts (revOp h) 7 E.a := by
  intro ht
  by_cases hb : b = 0
  · subst b
    have hn := D.y_ne D.binary
    rw [mul_zero,add_zero] at hn
    have hu := hd.resolve_left hn
    have H := D.zero_next D.binary hu
    have hs := D.binary.lift H.nx (D.step_zero hu) (D.skip (n := 5) ht)
    have ha := (D.allowed H (n := 2) hs).resolve_left D.a_ne
    obtain ⟨_,j,_,he,H',hs'⟩ := D.step_two H D.a_ne (n := 2) hs
    have hh := D.is_zero H' ha he (n := 0) hs'
    subst j
    exact Earlier.irrefl D.only.sq.base D.binary.nx (he.trans (earlier_edge D.binary.nx (D.step_zero hu)))
  have ha := D.double hb (starts_mono (by decide) ht)
  obtain ⟨_,j,_,he,H,hs⟩ := D.step_two D.binary hb (n := 3) (D.skip ht)
  have hh := D.is_zero H ha he (n := 1) hs
  subst j
  have hu := (D.six_long hd hb (starts_mono (by decide) ht)).1
  have ht' := H.lift (bin_ne _ _ _ _) (D.step_zero hu) hs
  exact D.a_ne (D.is_zero (D.zero_next H hu) ha
    ((earlier_edge H.nx (D.step_zero hu)).trans he) (n := 0) ht')

end BOne


end
end G10
end QR3
end PU2
