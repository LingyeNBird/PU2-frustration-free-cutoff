module

public import PU2.QutritRank3G10OneSideB1Cubic
public import PU2.QutritRank3G10OneSideBinPredPath

@[expose] public section


/-!
# The predecessor steps in (51)

A binary ray with x-coordinate one is parameterized by i through
y = d+ci. If two further predecessors exist, then i = 0 or a+ei = 0.
For nonzero i the next binary vertex occurs exactly two steps earlier.
The zero parameter instead gives an immediate binary predecessor.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

variable {E : Axes z} {a b c d e p q r i j : ℂ}

namespace Outer
variable (D : Outer h z E d b c p q r)
include D

lemma pair (u v : V) : tensorVecQ u v ∈ opKerQ h ↔
    ev z u * ev z v = 0 ∧ ev E.x u * ev E.y v =
      d * (ev E.x u * ev E.x v) + b * (ev E.x u * ev z v) + c * (ev z u * ev E.x v) ∧
    (ev E.y u - ev z u) * ev E.y v =
      p * (ev E.x u * ev E.x v) + q * (ev E.x u * ev z v) + r * (ev z u * ev E.x v) :=
  D.edge _ _

lemma first : tensorVecQ (E.point 0 1 1) E.a ∈ opKerQ h := by
  simp [D.pair,E.point_x,E.point_y,E.point_z,E.za,E.xa,E.ya]

lemma reach : Inbound h E.a (E.point 0 1 1) :=
  D.incoming.step (E.point_ne (Or.inr (Or.inl one_ne_zero))) D.first

lemma initial (hb : b ≠ 1) : ¬ HasPred h (E.point 0 1 1) := by
  rintro ⟨u,hu,he⟩
  have hx := D.outside E.ax E.az (D.reach.step hu he)
  rw [D.pair,E.point_x,E.point_y,E.point_z] at he
  obtain ⟨ht,h₁,h₂⟩ := he
  simp only [mul_zero,mul_one,add_zero,zero_add] at ht h₁ h₂
  have hy : ev E.x u = 0 := (mul_eq_zero.mp (show (b-1)*ev E.x u = 0
    by linear_combination -h₁)).resolve_left (sub_ne_zero.mpr hb)
  exact hx (by rw [hy,ht,mul_zero,sub_zero] at h₂; exact h₂)

lemma height_one (hp : NoPred h) (hb : b ≠ 1) : HeightBound h 1 :=
  first_pair_start (show Branch h E.a E.y from
    ⟨D.only.sq.base,hp,E.na,E.ny,D.branch_head E.ax E.az⟩) D.reach.nx D.first (D.initial hb)

end Outer

namespace BOne

def bin (E : Axes z) (d c i : ℂ) := E.point 1 (d+c*i) 0
lemma bin_ne (E : Axes z) (d c i : ℂ) : bin E d c i ≠ 0 := E.point_ne (Or.inl one_ne_zero)

variable (D : BOne h z E d c a b e)
include D

lemma second : tensorVecQ (bin E d c b) (E.point 0 1 1) ∈ opKerQ h := by
  rw [D.pair]
  simp [bin,E.point_x,E.point_y,E.point_z]

lemma binary : Inbound h E.a (bin E d c b) :=
  D.reach.step (bin_ne _ _ _ _) D.second

lemma skip (ht : Starts (revOp h) (n+2) E.a) : Starts (revOp h) n (bin E d c b) :=
  D.reach.lift D.binary.nx D.second (D.incoming.lift D.reach.nx D.first ht)

lemma y_ne (H : Inbound h E.a (bin E d c i)) : d+c*i ≠ 0 := by
  have hh := D.outside E.ax E.az H
  rwa [bin,E.point_y] at hh

lemma step_zero (hd : d = 1) :
    tensorVecQ (bin E d c a) (bin E d c 0) ∈ opKerQ h := by
  rw [D.pair]
  simp only [bin,E.point_x,E.point_y,E.point_z,hd]
  exact ⟨by ring,by ring,by ring⟩

def phi (d c a e i : ℂ) := i + (d*d+c*a+c*(e+d)*i)/(d+c*i)

lemma middle (H : Inbound h E.a (bin E d c i)) :
    tensorVecQ (E.point 1 (phi d c a e i) i) (bin E d c i) ∈ opKerQ h := by
  have hh := D.y_ne H
  rw [D.pair]
  simp only [bin,E.point_x,E.point_y,E.point_z,phi]
  refine ⟨by ring,by ring,?_⟩
  rw [add_sub_cancel_left,div_mul_cancel₀ _ hh]
  ring

lemma needed (H : Inbound h E.a (bin E d c i)) (hi : i ≠ 0)
    (ht : Starts (revOp h) (n+2) (bin E d c i)) : phi d c a e i = d+i := by
  have hn := E.point_ne (s := phi d c a e i) (t := i) (Or.inl (one_ne_zero : (1:ℂ) ≠ 0))
  obtain ⟨v,hv,_,he⟩ := starts_next (H.lift hn (D.middle H) ht)
  have hv' := (edge_rev _ _ _).mp he
  have hh := ((D.pair _ _).mp hv')
  rw [E.point_x,E.point_y,E.point_z] at hh
  obtain ⟨h₁,h₂,_⟩ := hh
  have hz := (mul_eq_zero.mp h₁).resolve_right hi
  have hx : ev E.x v ≠ 0 := fun hx =>
    (H.step hn (D.middle H)).ray_ne hv'
      (ray_of_mem hv (two_cuts_line E.na E.xa E.za E.forms.ac hx hz))
  apply mul_left_cancel₀ hx
  rw [hz] at h₂
  linear_combination h₂

lemma allowed (H : Inbound h E.a (bin E d c i))
    (ht : Starts (revOp h) (n+2) (bin E d c i)) : i = 0 ∨ a+e*i = 0 := by
  by_cases hi : i = 0
  · exact Or.inl hi
  have hh := D.needed H hi ht
  unfold phi at hh
  have he := div_eq_iff (D.y_ne H) |>.mp
    (show (d*d+c*a+c*(e+d)*i)/(d+c*i) = d by linear_combination hh)
  exact Or.inr ((mul_eq_zero.mp (show c*(a+e*i) = 0 by linear_combination he)).resolve_left D.c_ne)


lemma step_two (H : Inbound h E.a (bin E d c i)) (hi : i ≠ 0)
    (ht : Starts (revOp h) (n+2) (bin E d c i)) :
    d+i ≠ 0 ∧ ∃ j, j*(d+i) = a+b*i ∧ Earlier h (bin E d c j) (bin E d c i) ∧
      Inbound h E.a (bin E d c j) ∧ Starts (revOp h) n (bin E d c j) := by
  have h₁ := D.middle H
  rw [D.needed H hi ht] at h₁
  have hn := E.point_ne (s := d+i) (t := i) (Or.inl (one_ne_zero : (1:ℂ) ≠ 0))
  have hh := H.step hn h₁
  have hdi := D.outside E.ax E.az hh
  rw [E.point_y] at hdi
  let j := (a+b*i)/(d+i)
  have hj : j*(d+i) = a+b*i := div_mul_cancel₀ _ hdi
  have h₂ : tensorVecQ (bin E d c j) (E.point 1 (d+i) i) ∈ opKerQ h := by
    rw [D.pair]
    simp only [bin,E.point_x,E.point_y,E.point_z]
    exact ⟨by ring,by ring,by linear_combination c * hj⟩
  have hj' := bin_ne E d c j
  exact ⟨hdi,j,hj,(earlier_edge hn h₂).trans (earlier_edge H.nx h₁),hh.step hj' h₂,
    hh.lift hj' h₂ (H.lift hn h₁ ht)⟩

end BOne

end
end G10
end QR3
end PU2
