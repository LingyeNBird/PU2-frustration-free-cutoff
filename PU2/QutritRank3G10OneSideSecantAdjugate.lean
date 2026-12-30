module

public import PU2.QutritRank3G10OneSideSecantSetup

@[expose] public section


/-!
# The two by two elimination at an endpoint

The first adjugate gives the two rows of K. The next elimination
uses only linear combinations, including when the first coordinate
bi−q of the endpoint successor vanishes.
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
variable {F : Type} [Ring F] [Algebra ℂ F] {X Y Z A B M N L U V T K O C R S P Q : F}
variable {d b c p q r g s l i j k : ℂ}


structure Section (X Y Z B K : F) (d b c p q r g i : ℂ) : Prop where
  laws : Laws X Y Z d b c p q r
  bz : B*Z = 0
  x : K*Y - d • (K*X) = b • (K*Z) + B*Y - (d+c*g) • (B*X)
  y : i • (K*Y) - p • (K*X) = q • (K*Z) + delta d b g • (B*Y) - (p+r*g) • (B*X)

lemma section_of (H : Laws X Y Z d b c p q r) (ha : StartsAt X Y Z A s l)
    (J : End d b c p q r g s l i) :
    Section X Y Z (A*X*Z) (middle X Z A g d p s l i) d b c p q r g i := by
  let B := A*X*Z
  let O := changed X Z A g d p s l i
  have hb : B*Z = 0 := H.square _
  have hz : O*Z = -g • B := change_z H A g s l i
  have hy : O*Y = i • (B+O*X) - (d+b*g) • B := change_y H ha J
  constructor
  · exact H
  · exact hb
  · change (B+O*X)*Y - d • ((B+O*X)*X) =
      b • ((B+O*X)*Z) + B*Y - (d+c*g) • (B*X)
    rw [add_mul,add_mul,add_mul,hb,H.x_row,hz,smul_mul_assoc]
    module
  have hh := H.y_row O
  rw [hy,hz,sub_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc] at hh
  change i • ((B+O*X)*Y) - p • ((B+O*X)*X) =
    q • ((B+O*X)*Z) + delta d b g • (B*Y) - (p+r*g) • (B*X)
  rw [add_mul _ _ X,add_mul _ _ Z,hb,delta]
  linear_combination (norm := module) hh

def alpha (d c p r g i : ℂ) := p+r*g-i*(d+c*g)
def beta (d b g i : ℂ) := i-delta d b g
def gamma (d b p g : ℂ) := p-d*delta d b g

namespace Section
variable (H : Section X Y Z B K d b c p q r g i)
include H

lemma x_sec :
    (p-d*i) • (K*X) = alpha d c p r g i • (B*X) + beta d b g i • (B*Y) + (b*i-q) • (K*Z) := by
  unfold alpha beta
  linear_combination (norm := module) i • H.x - H.y

lemma y_sec :
    (p-d*i) • (K*Y) = (kap d c p r*g) • (B*X) + gamma d b p g • (B*Y) + det d b p q • (K*Z) := by
  unfold kap gamma det
  linear_combination (norm := module) p • H.x - d • H.y

end Section

structure Split (X Y Z M N : F) (d b c p q r : ℂ) : Prop where
  laws : Laws X Y Z d b c p q r
  y : N*Y = d • (N*X) + b • (N*Z)
  y' : M*Y = p • (N*X) + q • (N*Z)

lemma split_of (H : Laws X Y Z d b c p q r) (hb : B*Z = 0) :
    Split X Y Z (B*Y) (B*X) d b c p q r := by
  constructor
  · exact H
  · rw [H.x_row,hb,zero_mul,smul_zero,add_zero]
  rw [H.y_row,hb,zero_mul,zero_mul,smul_zero,add_zero,zero_add]

namespace Split
variable (H : Split X Y Z M N d b c p q r)
include H

lemma pair : N * W X Y Z d b = 0 ∧ M * Y = N * lam X Z p q := by
  constructor
  · rw [W,mul_sub,mul_sub,mul_smul_comm,mul_smul_comm,H.y,add_sub_cancel_left,sub_self]
  rw [H.y',lam,mul_add,mul_smul_comm,mul_smul_comm]

lemma boundary :
    N*Z*Z = 0 ∧ M*Z*Z = 0 ∧ N*X*W X Y Z d b = c • (N*Z*X) ∧
    (N*Y-N*Z)*Y = N*X*lam X Z p q + r • (N*Z*X) ∧
    M*X*W X Y Z d b = c • (M*Z*X) ∧
    (M*Y-M*Z)*Y = M*X*lam X Z p q + r • (M*Z*X) :=
  ⟨H.laws.square _,H.laws.square _,H.laws.x_law _,H.laws.y_law _,H.laws.x_law _,H.laws.y_law _⟩

end Split
end Secant


end
end G10
end QR3
end PU2
