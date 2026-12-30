module

public import PU2.QutritRank3G10OneSideB1Fifth

@[expose] public section


/-!
# Shorter binary vanishing for long incoming paths

A degree-five dependence removes one of the four generators.
For the longest paths the special relation x³zx = b x⁵ forces
three degree-six rows to vanish and degree seven then vanishes.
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

lemma degree5 (ho : Onto X Z X 3) (U : F) (hu : U ∈ part X Z 5) :
    ∃ i j k l : ℂ, U = i • (X*X*X*X*X) + j • (X*X*X*X*Z) + k • (X*X*X*Z*X) +
      l • (X*X*Z*X*X) := by
  obtain ⟨V,hv,rfl⟩ := ho.next U hu
  obtain ⟨W,hw,rfl⟩ := ho V hv
  obtain ⟨i,j,k,l,rfl⟩ := H.three W hw
  exact ⟨i,j,k,l,by simp only [mul_add,mul_smul_comm,← mul_assoc]⟩

lemma seven (ho : Onto X Z X 3) (ha : a+c*b-b ≠ 0)
    (hk : X*X*X*Z*X = b • (X*X*X*X*X)) : Dead X Z 7 1 := by
  have h₁ := congrArg (fun v => X*v) hk
  have h₂ := congrArg (fun v => v*X) hk
  have h₃ := congrArg (fun v => v*Z) hk
  have h₄ := congrArg (fun v => X*X*X*v) H.rule
  simp only [mul_add,mul_sub,mul_smul_comm,smul_mul_assoc,← mul_assoc] at h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃] at h₄
  have h₀ : X*X*X*X*X*X = 0 :=
    (smul_eq_zero.mp (show (a+c*b-b) • (X*X*X*X*X*X) = 0 by
      linear_combination (norm := module) -h₄)).resolve_left ha
  rw [h₀,smul_zero] at h₁ h₂
  apply dead_of_words
  intro U hu
  obtain ⟨V,hv,rfl⟩ := ho.next.next.next _ (word_mem hu)
  obtain ⟨W,hw,rfl⟩ := ho.next.next _ hv
  obtain ⟨i,j,k,l,rfl⟩ := H.degree5 ho W hw
  simp only [mul_add,mul_smul_comm,← mul_assoc,h₀,h₁,h₂,zero_mul,mul_zero,smul_zero,add_zero]

omit H in
theorem minus7 (D : Cubic X Z a 0 (-1) 1) (ha : a ≠ 0) (he : 1+a ≠ 0) :
    Dead X Z 7 1 := by
  have hn : a-(-1)*1 ≠ 0 := by rwa [mul_one,sub_neg_eq_add,add_comm]
  exact D.seven (D.ontoX one_ne_zero hn) (by simpa only [mul_zero,add_zero,sub_zero] using ha)
    (by rw [D.minus_case ha,zero_smul])

omit H in
lemma exceptional_onto (D : Cubic X Z (-b*c) b c 1) (hc : c ≠ 0) (hg : 1+b ≠ 0) :
    Onto X Z X 3 := by
  apply D.ontoX one_ne_zero
  rw [show -b*c-c*1 = -(c*(1+b)) by ring]
  exact neg_ne_zero.mpr (mul_ne_zero hc hg)

omit H in
theorem diagonal7 (D : Cubic X Z (-b*b) b b 1) (hb : b ≠ 0) (hg : 1+b ≠ 0) :
    Dead X Z 7 1 := by
  have he : -b*b+b*b-b ≠ 0 := by rw [neg_mul,neg_add_cancel,zero_sub]; exact neg_ne_zero.mpr hb
  apply D.seven (D.exceptional_onto hb hg) he
  have ht := D.dep hb
  unfold i5 k5 m5 l at ht
  apply sub_eq_zero.mp
  have hn : b^2*(1+b)^3 ≠ 0 := mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ hg)
  apply cancel_scale hn
  linear_combination (norm := module) ht


omit H in
lemma rank5 (D : Cubic X Z (-b*c) b c 1) (hb : b ≠ 0) (hc : c ≠ 0) (hg : 1+b ≠ 0)
    (he : c+1 ≠ 0) : finrank ℂ (part X Z 5) ≤ 3 := by
  have hn : i5 b c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb) hc) hg) hb)
      (pow_ne_zero _ he)
  apply rank_three (A := X*X*X*X*Z) (B := X*X*X*Z*X) (C := X*X*Z*X*X)
  intro U hu
  obtain ⟨i,j,k,t,hU⟩ := D.degree5 (D.exceptional_onto hc hg) U hu
  have hh := D.dep hc
  rw [add_assoc,add_eq_zero_iff_eq_neg] at hh
  have h₀ := congrArg ((i5 b c)⁻¹ • ·) hh
  rw [inv_smul_smul₀ hn] at h₀
  refine ⟨j,k-i*((i5 b c)⁻¹*k5 b c),t-i*((i5 b c)⁻¹*m5 b c),?_⟩
  rw [hU,h₀]
  module

omit H in
theorem long8 (D : Cubic X Z (-b*c) b c 1) (hf : Forbidden (-b*c) b c 1)
    (hb : b ≠ 0) (hc : c ≠ 0) (hg : 1+b ≠ 0) (he : c+1 ≠ 0) : Dead X Z 8 1 := by
  have ht := D.rank5 hb hc hg he
  exact D.zero_after hf (fun J => ⟨3,J.exceptional_onto hc hg⟩) (x_mem X Z)
    (D.exceptional_onto hc hg) (by decide : 3+2 ≤ 5) (by omega)

end Cubic
end Graded

end
end G10
end QR3
end PU2
