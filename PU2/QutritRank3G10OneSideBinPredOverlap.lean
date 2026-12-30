module

public import PU2.QutritRank3G10OneSideBinPredPath
public import PU2.QutritRank3G10OneSideBinPredAlternating

@[expose] public section


/-!
# Overlap identities for (55)

The parenthesizations of zyy and of (xx − γzx)yy give (56).
No inverses are used in these identities. The subsequent sixth
degree vanishing uses only nonvanishing of the cycle coefficient.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

variable {F : Type*} [Ring F] [Algebra ℂ F] {X Y Z : F} {c p q r : ℂ}

structure InnerAlg (X Y Z : F) (c p q r : ℂ) : Prop where
  zz : Z*Z = 0
  zy : Z*Y = X*X + c • (Z*X)
  yy : Y*Y = X*Y + p • (X*X) + q • (X*Z) + r • (Z*X)

lemma Inner.alg {E : Axes z} (D : Inner h z E 1 0 c p q r) :
    InnerAlg (QSkew.gen h E.x) (QSkew.gen h E.y) (QSkew.gen h z) c p q r := by
  obtain ⟨h₁,h₂,h₃⟩ := D.equations
  simp only [quad,one_smul,zero_smul,add_zero] at h₂ h₃
  have hh := (sub_mul (QSkew.gen h E.y) (QSkew.gen h E.x) (QSkew.gen h E.y)).symm.trans h₃
  exact ⟨h₁,h₂,by rw [sub_eq_iff_eq_add.mp hh]; abel⟩

namespace InnerAlg
variable (H : InnerAlg X Y Z c p q r)
include H

lemma zxx : Z*X*X = 0 := by
  have hh : Z*(Z*Y) = 0 := by rw [← mul_assoc,H.zz,zero_mul]
  rw [H.zy,mul_add,mul_smul_comm,← mul_assoc Z Z,H.zz,zero_mul,smul_zero,add_zero] at hh
  rwa [mul_assoc]

lemma xxy : X*X*Y = (1-c) • (Z*X*Y) + q • (Z*X*Z) := by
  have hh := mul_assoc Z Y Y
  rw [H.zy,H.yy,add_mul,smul_mul_assoc,mul_add,mul_add,mul_add,mul_smul_comm,
    mul_smul_comm,mul_smul_comm,← mul_assoc Z X X,H.zxx,smul_zero,add_zero,
    ← mul_assoc Z Z,H.zz,zero_mul,smul_zero,add_zero,← mul_assoc,← mul_assoc Z X] at hh
  rw [eq_sub_of_add_eq hh]
  module

lemma xxy_alt : (X*X - (1-c) • (Z*X))*Y = q • (Z*X*Z) := by
  rw [sub_mul,smul_mul_assoc,H.xxy,add_sub_cancel_left]

lemma xxxy : X*X*X*Y =
    -(p • (X*X*X*X)) - q • (X*X*X*Z) - r • (X*X*Z*X) + ((1-c)*r+c*q) • (Z*X*Z*X) := by
  have hh := mul_assoc (X*X - (1-c) • (Z*X)) Y Y
  rw [H.xxy_alt,H.yy,smul_mul_assoc,mul_assoc (Z*X) Z Y,H.zy] at hh
  simp only [sub_mul,mul_add,smul_mul_assoc,mul_smul_comm,← mul_assoc,H.zxx,zero_mul,
    smul_zero,zero_add,sub_zero] at hh
  linear_combination (norm := module) -hh

lemma four_y : (1-c) • (Z*X*Z*X*Y) = -(q • (Z*X*Z*X*Z)) := by
  have h₁ := congrArg (fun u => Z*(X*u)) H.xxy
  simp only [mul_add,mul_smul_comm,← mul_assoc,H.zxx,zero_mul] at h₁
  exact eq_neg_of_add_eq_zero_left h₁.symm

lemma six (he : (1-c)*r+c*q ≠ 0) : Z*X*Z*X*Z*X = 0 := by
  let A := Z*X*Z*X
  have hx : A*X = 0 := by rw [show A = Z*X*(Z*X) from (mul_assoc _ _ _),mul_assoc _ (Z*X),H.zxx,mul_zero]
  have hh := congrArg (fun u => u*Y) H.four_y
  change ((1-c) • (A*Y)) * Y = -(q • (A*Z)) * Y at hh
  rw [smul_mul_assoc,mul_assoc A Y Y,H.yy,neg_mul,smul_mul_assoc,mul_assoc A Z Y,H.zy] at hh
  simp only [mul_add,mul_smul_comm,← mul_assoc,hx,zero_mul,smul_zero,zero_add] at hh
  apply (smul_eq_zero.mp (show ((1-c)*r+c*q) • (A*Z*X) = 0 from ?_)).resolve_left he
  linear_combination (norm := module) hh

end InnerAlg


end
end G10
end QR3
end PU2
