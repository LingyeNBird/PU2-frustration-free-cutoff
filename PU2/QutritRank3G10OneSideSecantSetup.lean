module

public import PU2.QutritRank3G10OneSideSecantAction

@[expose] public section


/-!
# Secants of (51) as two elementary changes of row

Use g for the chord parameter, s for the binary intersection,
and s X + (1+l) Z for the value of Y on the initial plane. The
parameters i and j are roots of a single quadratic. A left prefix
at either root then has two simple evaluation formulas.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module QSkew
namespace Secant
variable {F : Type} [Ring F] [Algebra ℂ F] {X Y Z A B M N L U V T : F}
variable {d b c p q r g s l i j k : ℂ}

def W (X Y Z : F) (d b : ℂ) := Y - d • X - b • Z
def lam (X Z : F) (p q : ℂ) := p • X + q • Z
def delta (d b g : ℂ) := d + (b-1)*g
def det (d b p q : ℂ) := b*p - d*q
def kap (d c p r : ℂ) := d*r - p*c

structure Laws (X Y Z : F) (d b c p q r : ℂ) : Prop where
  zz : Z*Z = 0
  xy : X*Y = quad X Z d b c
  yy : (Y-Z)*Y = quad X Z p q r

structure Setup (d b c p q r g s l : ℂ) : Prop where
  c_ne : c ≠ 0
  gap : p ≠ d*d
  delta_ne : det d b p q ≠ 0
  tilt : b ≠ 1
  ng : g ≠ 0
  nl : l ≠ 0
  pivot : p - d*s ≠ 0
  chord : p - d*s + g*(q-b*s) = 0

def rootEq (d c p r s l i : ℂ) : Prop :=
  l*i*(i-d) = (r-c*s)*i - kap d c p r

def minors (d b c p q r i : ℂ) :=
  (b*i-q) * (p*(b*i-q) + r*(p-d*i)) -
    (d*(b*i-q)+c*(p-d*i)) * (det d b p q - (p-d*i))

structure End (d b c p q r g s l i : ℂ) : Prop extends Setup d b c p q r g s l where
  eqn : rootEq d c p r s l i
  off : p-d*i ≠ 0
  nz : i-delta d b g ≠ 0
  terminal : minors d b c p q r i ≠ 0

def StartsAt (X Y Z A : F) (s l : ℂ) := A*Y = s • (A*X) + (1+l) • (A*Z)

namespace Laws
variable (H : Laws X Y Z d b c p q r)
include H

lemma square (A : F) : A*Z*Z = 0 := by rw [mul_assoc,H.zz,mul_zero]

lemma x_row (A : F) :
    A*X*Y = d • (A*X*X) + b • (A*X*Z) + c • (A*Z*X) := by
  rw [mul_assoc,H.xy]
  simp only [quad,mul_add,mul_smul_comm,mul_assoc]

lemma y_row (A : F) :
    A*Y*Y = A*Z*Y + p • (A*X*X) + q • (A*X*Z) + r • (A*Z*X) := by
  have he := congrArg (fun u => A*u) H.yy
  simp only [quad,sub_mul,mul_sub,mul_add,mul_smul_comm,← mul_assoc] at he
  rw [sub_eq_iff_eq_add.mp he]
  abel

lemma x_law (A : F) : A*X*W X Y Z d b = c • (A*Z*X) := by
  rw [W,mul_sub,mul_sub,mul_smul_comm,mul_smul_comm,H.x_row]
  abel

lemma y_law (A : F) : (A*Y-A*Z)*Y = A*X*lam X Z p q + r • (A*Z*X) := by
  rw [sub_mul,H.y_row,lam,mul_add,mul_smul_comm,mul_smul_comm]
  abel

lemma initial (ha : StartsAt X Y Z A s l) :
    l • (A*Z*Y) = (p-d*s) • (A*X*X) + (q-b*s) • (A*X*Z) + (r-c*s) • (A*Z*X) := by
  have hh := H.y_row A
  rw [ha,add_mul,smul_mul_assoc,smul_mul_assoc,H.x_row] at hh
  linear_combination (norm := module) hh

end Laws

def slope (d p s l i : ℂ) := l*(i-d)/(p-d*s)

namespace End
variable (J : End d b c p q r g s l i)
include J

lemma left : slope d p s l i * (p-d*s) = l*(i-d) := div_mul_cancel₀ _ J.pivot

lemma right : c*l + slope d p s l i * (r-c*s) = l*i*slope d p s l i := by
  apply mul_right_cancel₀ J.pivot
  have hh := J.eqn
  unfold rootEq kap at hh
  linear_combination (r-c*s-l*i) * J.left - l * hh

lemma shifted : g * slope d p s l i * (q-b*s) = -l*(i-d) := by
  linear_combination slope d p s l i * J.chord - J.left

end End


def changed (X Z A : F) (g d p s l i : ℂ) :=
  -g • (A*X + slope d p s l i • (A*Z))

def middle (X Z A : F) (g d p s l i : ℂ) :=
  A*X*Z + changed X Z A g d p s l i * X

lemma change_z (H : Laws X Y Z d b c p q r) (A : F) (g s l i : ℂ) :
    changed X Z A g d p s l i * Z = -g • (A*X*Z) := by
  rw [changed,smul_mul_assoc,add_mul,smul_mul_assoc,H.square,smul_zero,add_zero]

lemma change_y (H : Laws X Y Z d b c p q r) (ha : StartsAt X Y Z A s l)
    (J : End d b c p q r g s l i) :
    changed X Z A g d p s l i * Y =
      i • middle X Z A g d p s l i - (d+b*g) • (A*X*Z) := by
  have h₁ := H.initial ha
  have h₂ := congrArg (fun u : ℂ => u • (A*X*X)) J.left
  have h₃ := congrArg (fun u : ℂ => u • (A*Z*X)) J.right
  have h₄ := congrArg (fun u : ℂ => u • (A*X*Z)) J.shifted
  apply sub_eq_zero.mp
  apply Graded.Cubic.cancel_scale J.nl
  simp only [middle,changed,smul_mul_assoc,add_mul,H.x_row]
  linear_combination (norm := module) (-g*slope d p s l i) • h₁ - g • h₂ - g • h₃ - h₄

lemma slope_ne (H : Setup d b c p q r g s l) (hi : i ≠ j) :
    slope d p s l i ≠ slope d p s l j := by
  intro he
  have ht := congrArg (· * (p-d*s)) he
  simp only [slope,div_mul_cancel₀ _ H.pivot] at ht
  exact hi (sub_left_inj.mp (mul_left_cancel₀ H.nl ht))

end Secant

lemma Outer.laws {E : Axes z} {d b c p q r : ℂ} (D : Outer h z E d b c p q r) :
    Secant.Laws (gen h E.x) (gen h E.y) (gen h z) d b c p q r :=
  ⟨D.equations.1,D.equations.2.1,D.equations.2.2⟩

end
end G10
end QR3
end PU2
