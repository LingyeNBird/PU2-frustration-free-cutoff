module

public import PU2.QutritRank3G10ExtraProdBlocks

@[expose] public section


/-!
# The zero outer coefficient

The two reductions of XZXZX give a fifth-degree identity. One
more letter kills both rows. A two-row recursion propagates this
vanishing back to the entire binary suffix of length seven.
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

structure Overlap (X Z : F) (a b : ℂ) : Prop where
  zz : Z*Z = 0
  step : X*Z*X = a • (X*X*X) + b • (X*X*Z)
  ha : a ≠ 0
  hb : b ≠ 0
  gap : 1+b ≠ 0

namespace Overlap
variable (H : Overlap X Z a b)
include H

lemma push (A : F) : A*X*Z*X = a • (A*X*X*X) + b • (A*X*X*Z) := by
  have hh := congrArg (fun u => A*u) H.step
  simpa only [mul_add,mul_smul_comm,← mul_assoc] using hh

lemma five : X*X*X*Z*X = 0 := by
  have h₁ := congrArg (fun u => u*Z*X) H.step
  have h₂ := congrArg (fun u => X*Z*u) H.step
  have h₃ := congrArg (fun u => u*X*X) H.step
  have h₄ := congrArg (fun u => u*X*Z) H.step
  have h₅ := congrArg (fun u => u*X) (H.push X)
  have h₆ := congrArg (fun u => u*Z) (H.push X)
  have h₇ := H.push (X*X)
  have h₀ (M : F) : M*Z*Z = 0 := by rw [mul_assoc,H.zz,mul_zero]
  simp only [mul_add,add_mul,smul_mul_assoc,mul_smul_comm,← mul_assoc,h₀,zero_mul]
    at h₁ h₂ h₃ h₄ h₅ h₆
  apply Graded.Cubic.cancel_scale (mul_ne_zero (mul_ne_zero H.ha H.hb) H.gap)
  linear_combination (norm := module) h₁ - h₂ - a • h₃ - b • h₄ - (a*b) • h₅ -
    (b*b) • h₆ + (a+a*b) • h₇

lemma both : X*X*X*X*X*X = 0 ∧ X*X*X*X*X*Z = 0 := by
  have h₁ := H.push (X*X)
  rw [H.five] at h₁
  have h₂ := congrArg (fun u => u*Z) h₁
  rw [zero_mul,add_mul,smul_mul_assoc,smul_mul_assoc,mul_assoc _ Z Z,H.zz,mul_zero,
    smul_zero,add_zero] at h₂
  have h₃ := congrArg (fun u => u*X) h₁
  have h₄ := congrArg (fun u => X*u) H.five
  simp only [mul_zero,← mul_assoc] at h₄
  rw [zero_mul,add_mul,smul_mul_assoc,smul_mul_assoc,h₄,smul_zero,add_zero] at h₃
  exact ⟨Graded.Cubic.cancel_scale H.ha h₃.symm,Graded.Cubic.cancel_scale H.ha h₂.symm⟩

lemma retreat (A : F) (h₁ : Kill X Z n (A*X*X*X)) (h₂ : Kill X Z n (A*X*X*Z)) :
    Kill X Z (n+1) (A*X*X) ∧ Kill X Z (n+1) (A*X*Z) := by
  -- This step is used with a prefix ending in X.
  refine ⟨⟨h₁,h₂⟩,?_,?_⟩
  · rw [H.push]
    exact (h₁.smul a).add (h₂.smul b)
  rw [mul_assoc,H.zz,mul_zero]
  exact Kill.zero _ _ _

lemma seven : Dead X Z 7 1 := by
  obtain ⟨hx,hz⟩ := H.both
  obtain ⟨h₁,g₁⟩ := H.retreat (n := 0) (X*X*X) hx hz
  obtain ⟨h₂,g₂⟩ := H.retreat (X*X) h₁ g₁
  obtain ⟨h₃,g₃⟩ := H.retreat X h₂ g₂
  have hh := H.retreat 1 (n := 3) (by rw [one_mul]; exact h₃) (by rw [one_mul]; exact g₃)
  rw [one_mul] at hh
  apply Blocks.finish H.zz
  rw [Blocks,one_mul,Kill]
  exact hh

end Overlap

lemma Form.overlap (H : Form X Y Z k l p q r 0) (hp : p ≠ 0) (hr : r ≠ 0) (he : p ≠ r) :
    Overlap X Z (-1/r) (-p/r) := by
  refine ⟨H.zz,?_,div_ne_zero (neg_ne_zero.mpr one_ne_zero) hr,
    div_ne_zero (neg_ne_zero.mpr hp) hr,?_⟩
  · have ht := congrArg (fun u => X*u) H.sum
    simp only [form,mul_add,mul_smul_comm,← mul_assoc,H.xy,zero_mul,mul_zero,zero_smul,
      smul_zero,add_zero] at ht
    have ha : r * (-1/r) = -1 := mul_div_cancel₀ _ hr
    have hb : r * (-p/r) = -p := mul_div_cancel₀ _ hr
    apply sub_eq_zero.mp
    apply Graded.Cubic.cancel_scale hr
    rw [smul_sub,smul_add,smul_smul,smul_smul,ha,hb]
    linear_combination (norm := module) ht
  intro hh
  apply he
  have ht := congrArg (· * r) hh
  rw [add_mul,div_mul_cancel₀ _ hr,one_mul,zero_mul] at ht
  linear_combination -ht

theorem outer_zero (P : ProdForm h z E S) (hs : P.s = 0) : ¬ IsFF1DOpenQ h 14 := by
  obtain ⟨hp,_,hr⟩ := zero_parameters P hs
  have hh := laws P
  rw [hs] at hh
  exact branch_cutoff E P.table.sq.base (branch P) (no_four P hs)
    (hh.overlap hp hr P.p_ne_r).seven (by decide)

end Additional

end
end G10
end QR3
end PU2
