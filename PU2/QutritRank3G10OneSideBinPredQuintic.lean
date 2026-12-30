module

public import PU2.QutritRank3G10OneSideBinPredOverlap

@[expose] public section


/-!
# The degree-five relation (57)

Scalar coefficients are kept in the base field. All displayed
identities hold in the algebra itself, including the two power
consequences obtained by right multiplication.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open QSkew Alternating
variable {F : Type*} [Ring F] [Algebra ℂ F] {X Y Z : F} {c p q r : ℂ}

namespace InnerAlg
variable (H : InnerAlg X Y Z c p q r)
include H

lemma trail_xx (U : F) : U*Z*X*X = 0 := by
  rw [mul_assoc U Z X,mul_assoc U (Z*X) X,H.zxx,mul_zero]

lemma trail_zz (U : F) : U*Z*Z = 0 := by rw [mul_assoc,H.zz,mul_zero]

lemma trail_y (U : F) : U*Z*Y = U*X*X + c • (U*Z*X) := by
  rw [mul_assoc,H.zy,mul_add,mul_smul_comm,← mul_assoc,← mul_assoc]

omit H [Algebra ℂ F] in
lemma trail_three (U : F) : U*Z*X*Z*X*Z*X = U*(Z*X*Z*X*Z*X) := by simp only [mul_assoc]

def lam (c p r : ℂ) := p*(1-c)+r

def eta (c q r : ℂ) := (1-c)*r+c*q

def a₀ (c p q r : ℂ) := lam c p r*p-q*(1-c)
def a₁ (c p q r : ℂ) := lam c p r*q
def a₂ (c p q r : ℂ) := lam c p r*r-c*q*(1-c)
def a₄ (c p q r : ℂ) := -eta c q r*(lam c p r+(1-c))
def a₅ (c q r : ℂ) := -eta c q r*q

lemma quintic :
    a₀ c p q r • (X*X*X*X*X) + a₁ c p q r • (X*X*X*X*Z) +
    a₂ c p q r • (X*X*X*Z*X) + (r*q) • (X*X*Z*X*Z) +
    a₄ c p q r • (X*Z*X*Z*X) + a₅ c q r • (Z*X*Z*X*Z) = 0 := by
  have h₁ := congrArg (fun t => t*Y) H.xxxy
  have h₂ := congrArg (fun t => X*X*X*t) H.yy
  have h₃ := congrArg (fun t => X*t) H.xxxy
  have h₄ := congrArg (fun t => X*X*t) H.xxy
  simp only [mul_add,mul_sub,mul_neg,mul_smul_comm,add_mul,sub_mul,neg_mul,smul_mul_assoc,
    ← mul_assoc] at h₁ h₂ h₃ h₄
  rw [H.trail_y] at h₁
  unfold a₀ a₁ a₂ a₄ a₅ lam eta
  linear_combination (norm := module) (1-c) • (h₂ - h₁) + (p*(1-c)+r+(1-c)) • h₃ -
    r • h₄ - ((1-c)*r+c*q) • H.four_y

lemma power_seven (ha : a₀ c p q r ≠ 0) : X^7 = 0 := by
  have hh := congrArg (fun u => u*X*X) H.quintic
  simp only [add_mul,smul_mul_assoc,H.trail_xx,zero_mul,smul_zero,add_zero] at hh
  simpa only [pow_succ,pow_zero,one_mul] using (smul_eq_zero.mp hh).resolve_left ha


omit H in
lemma a0_free (ha : a₀ c p q r = 0) (hq : q ≠ 0) (hc : 1-c ≠ 0) :
    p ≠ 0 ∧ a₁ c p q r ≠ 0 := by
  have hh : lam c p r * p ≠ 0 := (sub_eq_zero.mp ha).trans_ne (mul_ne_zero hq hc)
  exact ⟨right_ne_zero_of_mul hh,mul_ne_zero (left_ne_zero_of_mul hh) hq⟩

lemma prefix_zero (ha : a₀ c p q r = 0) (hq : q ≠ 0) (hc : 1-c ≠ 0)
    (he : (1-c)*r+c*q ≠ 0) : X^4 * tail X Z 4 = 0 := by
  have hh := congrArg (fun u => u*X*Z*X) H.quintic
  simp only [ha,zero_smul,zero_add,add_mul,smul_mul_assoc,H.trail_xx,H.six he,
    zero_mul,smul_zero,add_zero] at hh
  rw [trail_three (X*X),H.six he,mul_zero,smul_zero,add_zero] at hh
  have h₁ := (a0_free ha hq hc).2
  simpa [pow_succ,tail,← mul_assoc] using (smul_eq_zero.mp hh).resolve_left h₁

lemma eight_y : (1-c) • (X*X*X*Z*X*Y*X*X) = -(p • (X*X*X*X*X*X*X*X)) := by
  have h₁ := congrArg (fun u => X*X*X*u*X*X) H.xxy
  have h₂ := congrArg (fun u => X*X*u*X*X) H.xxxy
  simp only [mul_add,mul_sub,mul_neg,mul_smul_comm,add_mul,sub_mul,neg_mul,smul_mul_assoc,
    ← mul_assoc,H.trail_xx,smul_zero,add_zero,sub_zero] at h₁ h₂
  exact h₁.symm.trans h₂

lemma power_eight (ha : a₀ c p q r = 0) (hq : q ≠ 0) (hc : 1-c ≠ 0) : X^8 = 0 := by
  have h₁ := congrArg (fun u => X*u*X*X) H.four_y
  simp only [mul_smul_comm,mul_neg,neg_mul,smul_mul_assoc,← mul_assoc,H.trail_xx,
    smul_zero,neg_zero] at h₁
  have he := (smul_eq_zero.mp h₁).resolve_left hc
  have hh := congrArg (fun u => u*Y*X*X) H.quintic
  simp only [ha,zero_smul,zero_add,add_mul,smul_mul_assoc,H.trail_y,
    H.trail_xx,zero_mul,he,smul_zero,add_zero] at hh
  have ht : (1-c)*a₁ c p q r - p*a₂ c p q r ≠ 0 := by
    have h₀ : (1-c)*a₁ c p q r - p*a₂ c p q r = (1-c)*p*q := by
      unfold a₁ a₂ lam
      unfold a₀ lam at ha
      linear_combination -r * ha
    rw [h₀]
    exact mul_ne_zero (mul_ne_zero hc (a0_free ha hq hc).1) hq
  apply (smul_eq_zero.mp (show ((1-c)*a₁ c p q r - p*a₂ c p q r) • X^8 = 0 from ?_)).resolve_left ht
  simp only [pow_succ,pow_zero,one_mul]
  linear_combination (norm := module) (1-c) • hh - (a₂ c p q r) • H.eight_y

end InnerAlg

end
end G10
end QR3
end PU2
