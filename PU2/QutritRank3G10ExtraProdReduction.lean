module

public import PU2.QutritRank3G10ExtraProdModel

@[expose] public section


/-!
# Weighted block relations without rescaling

Use H = XX + p U and N = XH + r UX with U = XZ. The two rows
of the representation are the commutative specialization of the
coefficients L and P in LX + PU = 0.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module QSkew
namespace Additional
variable {F : Type} [Ring F] [Algebra ℂ F] {X Y Z U W A B T J : F}
variable {S : Pair} {E : Axes z} {k l p q r s a b i j : ℂ}

def H (X Z : F) (p : ℂ) := X*X+p • (X*Z)
def N (X Z : F) (p r : ℂ) := X*H X Z p+r • (X*Z*X)

def L (X Z : F) (k l p r s : ℂ) :=
  a₁ k l p s • (X*X*X) + a₂ k l p r s • (X*X*Z) + a₃ k r s • (X*Z*X)
def P (X Z : F) (l p q r s : ℂ) :=
  b₁ l p q s • (X*X) + b₂ p q r s • (X*Z)

namespace Form
variable (D : Form X Y Z k l p q r s)
include D

lemma zero_z (A : F) : A*Z*Z = 0 := by rw [mul_assoc,D.zz,mul_zero]
lemma zero_y (A : F) : A*X*Y = 0 := by rw [mul_assoc,D.xy,mul_zero]

lemma uy : s • (X*Z*Y) = -N X Z p r := by
  have ht := congrArg (fun u => X*u) D.sum
  simp only [form,N,H,mul_add,mul_smul_comm,← mul_assoc,D.xy,zero_mul,mul_zero] at ht ⊢
  linear_combination (norm := module) ht

lemma ny : s • (N X Z p r*Y) = -p • (X*N X Z p r) := by
  have ht := congrArg (fun u => X*u) D.uy
  simp only [N,H,mul_add,mul_smul_comm,add_mul,smul_mul_assoc,mul_neg,← mul_assoc,D.zero_y]
    at ht ⊢
  linear_combination (norm := module) p • ht

lemma nz : N X Z p r*Z = X*X*X*Z + r • (X*Z*X*Z) := by
  simp only [N,H,mul_add,mul_smul_comm,add_mul,smul_mul_assoc,← mul_assoc,D.zero_z,
    smul_zero,add_zero]

lemma reduce :
    (s*s) • (X*Z*H X Z p) + (l*p) • (X*N X Z p r) -
      (k*s) • (N X Z p r*X) - (q*s) • (N X Z p r*Z) = 0 := by
  have h₀ := congrArg (fun u => X*Z*u) D.sum
  have h₁ := congrArg (fun u => u*X) D.uy
  have h₂ := congrArg (fun u => u*Y) D.uy
  have h₃ := congrArg (fun u => u*Z) D.uy
  simp only [form,H,mul_add,mul_smul_comm,← mul_assoc,D.zero_z,zero_mul,mul_zero] at h₀ ⊢
  simp only [smul_mul_assoc,neg_mul] at h₁ h₂ h₃
  linear_combination (norm := module) (s*s) • h₀ - (k*s) • h₁ - (l*s) • h₂ -
    (q*s) • h₃ + l • D.ny

lemma block_relation : L X Z k l p r s*X + P X Z l p q r s*(X*Z) = 0 := by
  have he := D.reduce
  rw [D.nz] at he
  simp only [L,P,H,N,a₁,a₂,a₃,b₁,b₂,add_mul,smul_mul_assoc,mul_add,mul_smul_comm,
    ← mul_assoc] at he ⊢
  linear_combination (norm := module) he


lemma terminal : L X Z k l p r s*(X*Z) = 0 ∧ P X Z l p q r s*N X Z p r = 0 := by
  constructor
  · have hz := congrArg (fun u => u*Z) D.block_relation
    rw [zero_mul,add_mul,mul_assoc _ X Z,mul_assoc _ (X*Z) Z,D.zero_z,mul_zero,add_zero] at hz
    exact hz
  have hy := congrArg (fun u => u*Y) D.block_relation
  rw [zero_mul,add_mul,D.zero_y,zero_add,mul_assoc] at hy
  rw [← neg_eq_zero,← mul_neg,← D.uy,mul_smul_comm,hy,smul_zero]

lemma lower : P X Z l p q r s*(X*Z)*H X Z p = 0 := by
  have hu := D.terminal.1
  have ht : L X Z k l p r s*N X Z p r = 0 := by
    rw [← neg_eq_zero,← mul_neg,← D.uy,mul_smul_comm,← mul_assoc,hu,zero_mul,smul_zero]
  rw [N,mul_add,mul_smul_comm,← mul_assoc,← mul_assoc,hu,zero_mul,smul_zero,add_zero] at ht
  have hh := congrArg (fun u => u*H X Z p) D.block_relation
  rwa [zero_mul,add_mul,ht,zero_add] at hh

lemma upper : P X Z l p q r s*X*H X Z p = -r • (P X Z l p q r s*(X*Z)*X) := by
  have ht := D.terminal.2
  rw [N,mul_add,mul_smul_comm,← mul_assoc,← mul_assoc] at ht
  rw [eq_neg_of_add_eq_zero_left ht,neg_smul]

end Form
end Additional

end
end G10
end QR3
end PU2
