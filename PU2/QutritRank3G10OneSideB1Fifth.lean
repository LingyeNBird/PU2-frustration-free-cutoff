module

public import PU2.QutritRank3G10OneSideB1Four

@[expose] public section


/-!
# The degree-five dependence of the four rows

All reductions use the cubic and the two square overlaps. In the
case a = −bc, clearing two factors of 1+b gives a coefficient
−bc(1+b)b(c+1)² of x⁵. We retain the other coefficients to handle
the diagonal subcase c = b. No freeness of the four rows is used.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module QSkew
namespace Graded
variable {F : Type} [Ring F] [Algebra ℂ F]
variable {X Z U V W T : F} {i j k : ℕ}

namespace Cubic
variable {a b c : ℂ} (H : Cubic X Z a b c 1)
include H

lemma rule : Z*X*Z = a • (X*X*X) + b • (X*X*Z) + c • (X*Z*X) - Z*X*X := by
  simpa only [one_smul] using H.zxz

lemma zxxz : Z*X*X*Z = (a+b*c) • (X*X*X*Z) +
    c • (a • (X*X*X*X) + c • (X*X*Z*X) - X*Z*X*X) := by
  have hh := congrArg (fun u => u*Z) H.rule
  have hh' := congrArg (fun u => X*u) H.rule
  simp only [mul_add,mul_sub,add_mul,sub_mul,mul_smul_comm,smul_mul_assoc,← mul_assoc,
    H.zz_end,smul_zero,add_zero] at hh hh'
  linear_combination (norm := module) hh + c • hh'

lemma zxxx :
    (c-a) • (Z*X*X*X) =
      (a*c*(1+b)) • (X*X*X*X) + (b*(a+b*c)) • (X*X*X*Z) +
      (b*c*(c+1)) • (X*X*Z*X) + (c*(c-b)) • (X*Z*X*X) := by
  have h₁ := congrArg (fun u => Z*u) H.rule
  have h₂ := congrArg (fun u => u*X) H.rule
  simp only [mul_add,mul_sub,add_mul,sub_mul,mul_smul_comm,smul_mul_assoc,← mul_assoc,
    H.zz,zero_mul,sub_zero] at h₁ h₂
  linear_combination (norm := module) h₁ + c • h₂ + b • H.zxxz

lemma defect :
    a • (X*X*X*X*Z + X*X*X*X*X) + b • (X*X*Z*X*Z) +
    c • (X*Z*X*X*Z) + b • (X*X*Z*X*X) + c • (X*Z*X*X*X) -
    (1+b) • (Z*X*X*X*Z) - (a+1) • (Z*X*X*X*X) - c • (Z*X*X*Z*X) = 0 := by
  have hh := congrArg (fun u => Z*X*u) H.rule
  simp only [mul_add,mul_sub,mul_smul_comm,← mul_assoc] at hh
  rw [H.rule] at hh
  simp only [add_mul,sub_mul,smul_mul_assoc] at hh
  linear_combination (norm := module) hh

omit H in
lemma minus_case (D : Cubic X Z a 0 (-1) 1) (ha : a ≠ 0) : X*X*X*Z*X = 0 := by
  have hl : (a+1) • (Z*X*X*X) = a • (X*X*X*X) - X*Z*X*X := by
    linear_combination (norm := module) -D.zxxx
  have h₁ := congrArg (fun u => u*X) hl
  have h₂ := congrArg (fun u => u*Z) hl
  have h₃ := congrArg (fun u => X*u) hl
  have h₄ := congrArg (fun u => X*u) D.zxxz
  have h₅ := congrArg (fun u => u*X) D.zxxz
  simp only [mul_add,mul_sub,add_mul,sub_mul,mul_smul_comm,smul_mul_assoc,← mul_assoc] at h₁ h₂ h₃ h₄ h₅
  apply (smul_eq_zero.mp (show (a*a) • (X*X*X*Z*X) = 0 from ?_)).resolve_left (mul_ne_zero ha ha)
  linear_combination (norm := module) (a+1) • D.defect + (a+1) • h₁ + h₂ - h₃ +
    a • h₄ - (a+1) • h₅


def l (b c : ℂ) := (1+b)*c*(1+c) - (-b*c+1)*(c-b)

def i5 (b c : ℂ) := (-b*c)*(1+b)*b*(c+1)^2
def k5 (b c : ℂ) := l b c*(b*(c+1))
def m5 (b c : ℂ) := (1+b)^2*b - (1+b)*(-b*c+1)*(b*(c+1)) -
  (1+b)^2*c^3 + l b c*(c-b)

omit H in
lemma cancel_scale {t : ℂ} (ht : t ≠ 0) {V : F} (he : t • V = 0) : V = 0 :=
  (smul_eq_zero.mp he).resolve_left ht

omit H in
lemma left_rule (D : Cubic X Z (-b*c) b c 1) (hc : c ≠ 0) :
    (1+b) • (Z*X*X*X) = ((-b*c)*(1+b)) • (X*X*X*X) +
      (b*(c+1)) • (X*X*Z*X) + (c-b) • (X*Z*X*X) := by
  apply sub_eq_zero.mp
  apply cancel_scale hc
  linear_combination (norm := module) D.zxxx

set_option maxHeartbeats 1600000 in
omit H in
lemma dep (D : Cubic X Z (-b*c) b c 1) (hc : c ≠ 0) :
    i5 b c • (X*X*X*X*X) + k5 b c • (X*X*X*Z*X) + m5 b c • (X*X*Z*X*X) = 0 := by
  have h₁ := congrArg (fun u => u*X) (D.left_rule hc)
  have h₂ := congrArg (fun u => u*Z) (D.left_rule hc)
  have h₃ := congrArg (fun u => X*u) (D.left_rule hc)
  have h₄ := congrArg (fun u => X*u) D.zxxz
  have h₅ := congrArg (fun u => u*X) D.zxxz
  have h₆ := congrArg (fun u => X*X*u) D.rule
  simp only [mul_add,mul_sub,add_mul,sub_mul,mul_smul_comm,smul_mul_assoc,← mul_assoc] at h₁ h₂ h₃ h₄ h₅ h₆
  unfold i5 k5 m5 l
  linear_combination (norm := module)
    (1+b)^2 • D.defect + ((1+b)*(-b*c+1)) • h₁ + (1+b)^2 • h₂ -
    ((1+b)*c*(1+c)-(-b*c+1)*(c-b)) • h₃ - ((1+b)^2*b) • h₄ +
    ((1+b)^2*c) • h₅ - ((1+b)^2*(-b*c)) • h₆

end Cubic
end Graded

end
end G10
end QR3
end PU2
