module

public import PU2.QutritRank3G10OneSideBinPredQuintic

@[expose] public section


/-!
# The binary predecessor cutoff

In (55) a nonunit zx coefficient gives binary vanishing at eleven.
The unit case gives vanishing at nine. Together with the backward
path bounds both cases give the same test at fourteen.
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

lemma shift5 (h₇ : X^7 = 0) (hq : q ≠ 0) (he : (1-c)*r+c*q ≠ 0) :
    X^6 * tail X Z 5 = 0 := by
  have hh := congrArg (fun v => X^6*v) H.quintic
  rw [show X^7 = X^6*X from pow_succ _ _] at h₇
  simp only [mul_add,mul_smul_comm,← mul_assoc,h₇,mul_zero,zero_mul,smul_zero,zero_add] at hh
  have h₅ : a₅ c q r ≠ 0 := mul_ne_zero (neg_ne_zero.mpr he) hq
  simpa [tail,← mul_assoc] using (smul_eq_zero.mp hh).resolve_left h₅

theorem eleven (hq : q ≠ 0) (hc : 1-c ≠ 0) (he : (1-c)*r+c*q ≠ 0) : Dead X Z 11 1 := by
  have ht : tail X Z 6 = 0 := by simpa [tail] using H.six he
  apply kill H.zz H.zxx ht
  intro i hi _
  by_cases ha : a₀ c p q r = 0
  · by_cases hu : i < 4
    · rw [high_power (H.power_eight ha hq hc) (by omega),zero_mul]
    have hv := H.prefix_zero ha hq hc he
    interval_cases i
    · rw [show 11-4 = 3+4 by decide,pow_add, mul_assoc,hv,mul_zero]
    rw [show 11-5 = 2+4 by decide,pow_add,mul_assoc,← add_z X Z (by decide : 4%2 = 0),
      ← mul_assoc (X^4),hv,zero_mul,mul_zero]
  by_cases hu : i = 5
  · subst i
    exact H.shift5 (H.power_seven ha) hq he
  rw [high_power (H.power_seven ha) (by omega),zero_mul]

end InnerAlg

namespace InnerAlg
variable (H : InnerAlg X Y Z 1 p q r)
include H

lemma quartic :
    p • (X*X*X*X) + q • (X*X*X*Z) + r • (X*X*Z*X) + q • (X*Z*X*Z) - q • (Z*X*Z*X) = 0 := by
  have h₁ := congrArg (fun t => X*t) H.xxy
  have h₂ := H.xxxy
  simp only [sub_self,zero_smul,zero_mul,one_mul,zero_add,mul_smul_comm,← mul_assoc] at h₁ h₂
  linear_combination (norm := module) h₂ - h₁

lemma fifth (hq : q ≠ 0) : Z*X*Z*X*Z = 0 := by
  have ht := H.four_y
  rw [sub_self,zero_smul,eq_comm,neg_eq_zero,smul_eq_zero] at ht
  exact ht.resolve_left hq

lemma sixth (hp : p ≠ 0) : X^6 = 0 := by
  have hh := congrArg (fun u => u*X*X) H.quartic
  simp only [sub_mul,add_mul,smul_mul_assoc,H.trail_xx,zero_mul,smul_zero,add_zero,sub_zero] at hh
  simpa only [pow_succ,pow_zero,one_mul] using (smul_eq_zero.mp hh).resolve_left hp


lemma shift4 (hq : q ≠ 0) (hx : X^6 = 0) : X^5 * tail X Z 4 = 0 := by
  have hh := congrArg (fun t => X^5*t) H.quartic
  rw [show X^6 = X^5*X from pow_succ _ _] at hx
  simp only [mul_add,mul_sub,mul_smul_comm,← mul_assoc,hx,mul_zero,zero_mul,smul_zero,zero_add,
    zero_sub,neg_eq_zero] at hh
  simpa [tail,← mul_assoc] using (smul_eq_zero.mp hh).resolve_left hq

omit H in
lemma small (K : InnerAlg X Y Z 1 0 q r) (hr : r ≠ 0) (hq : q ≠ 0) :
    X*X*Z*X*Z = 0 ∧ X^7 = 0 := by
  have hh := K.quartic
  rw [zero_smul,zero_add] at hh
  have hv := congrArg (fun u => u*Z) hh
  simp only [add_mul,sub_mul,smul_mul_assoc,K.trail_zz,K.fifth hq,zero_mul,smul_zero,
    zero_add,add_zero,sub_zero] at hv
  have h₁ := (smul_eq_zero.mp hv).resolve_left hr
  have hu := congrArg (fun u => X*u*X) hh
  simp only [mul_add,mul_sub,mul_smul_comm,sub_mul,add_mul,smul_mul_assoc,← mul_assoc,
    K.trail_xx,h₁,mul_zero,zero_mul,smul_zero,add_zero,sub_zero] at hu
  have h₂ := (smul_eq_zero.mp hu).resolve_left hq
  have ht := congrArg (fun u => X*X*u) hh
  simp only [mul_add,mul_sub,mul_smul_comm,← mul_assoc,h₁,h₂,
    show X*X*X*Z*X*Z = 0 by simpa only [← mul_assoc,mul_zero] using congrArg (X * ·) h₁,
    mul_zero,zero_mul,smul_zero,add_zero,sub_zero] at ht
  have h₃ := (smul_eq_zero.mp ht).resolve_left hq
  have he := K.trail_y (X*X*X*X*X)
  rw [h₃,zero_mul,zero_mul,smul_zero,add_zero] at he
  exact ⟨h₁,by simpa only [pow_succ,pow_zero,one_mul] using he.symm⟩

theorem nine (hq : q ≠ 0) (hr : r ≠ 0) : Dead X Z 9 1 := by
  have ht : tail X Z 5 = 0 := by simpa [tail] using H.fifth hq
  apply kill H.zz H.zxx ht
  intro i hi _
  by_cases hp : p = 0
  · subst p
    obtain ⟨h₁,h₂⟩ := H.small hr hq
    by_cases hl : i < 3
    · rw [high_power h₂ (by omega),zero_mul]
    have hs : X^2 * tail X Z 3 = 0 := by simpa [tail,pow_two,← mul_assoc] using h₁
    interval_cases i
    · rw [show 9-3 = 4+2 by decide,pow_add,mul_assoc,hs,mul_zero]
    rw [show 9-4 = 3+2 by decide,pow_add,mul_assoc,← add_x X Z (by decide : 3%2 ≠ 0),
      ← mul_assoc (X^2),hs,zero_mul,mul_zero]
  by_cases h₀ : i = 4
  · subst i
    exact H.shift4 hq (H.sixth hp)
  rw [high_power (H.sixth hp) (by omega),zero_mul]

end InnerAlg

theorem Inner.cutoff {E : Axes z} (D : Inner h z E 1 0 c p q r)
    (hp : NoPred h ∨ ¬ SimpleIn h z) : ¬ IsFF1DOpenQ h 14 := by
  have hq := D.q_ne hp
  by_cases hc : c = 1
  · subst c
    exact branch_cutoff E D.only.sq.base D.branch (D.four hq)
      (D.alg.nine hq D.r_ne) (by decide)
  have ht := sub_ne_zero.mpr (Ne.symm hc)
  exact branch_cutoff E D.only.sq.base D.branch (D.two ht)
    (D.alg.eleven hq ht (D.eta hq)) (by decide)

end
end G10
end QR3
end PU2
