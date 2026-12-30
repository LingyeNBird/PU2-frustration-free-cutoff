module

public import PU2.QutritRank3G10OneSideB1Rows
public import PU2.QutritRank3G10OneSideB1Cubic

@[expose] public section


/-!
# Surjectivity at degree four

Test after a left letter x+t z. The two overlaps with the square
and the right x multiple of the cubic give three scalar-linear
conditions. They detect x in the ordinary case and x+a⁻¹z in
the exceptional case.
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
variable {a b c d t : ℂ}
namespace Cubic
variable (H : Cubic X Z a b c d)
include H

lemma zz_end (U : F) : U*Z*Z = 0 := by rw [mul_assoc,H.zz,mul_zero]

lemma conditions {G : Type} [AddCommGroup G] [Module ℂ G] (f : F →ₗ[ℂ] G)
    (hf : ∀ A ∈ part X Z 3, f (X*A) = -(t • f (Z*A))) :
    a • f (Z*X*X*X) + b • f (Z*X*X*Z) + c • f (Z*X*Z*X) = 0 ∧
    (1+b*t) • f (Z*X*Z*X) + (d+a*t) • f (Z*X*X*X) = 0 ∧
    (d+a*t) • f (Z*X*X*Z) = 0 := by
  have hx := x_mem X Z
  have hz := z_mem X Z
  have h₁ := hf _ (triple_mem hx hx hx)
  have h₂ := hf _ (triple_mem hx hx hz)
  have h₃ := hf _ (triple_mem hx hz hx)
  have h₄ := hf _ (triple_mem hz hx hx)
  have h₅ := hf _ (triple_mem hz hx hz)
  simp only [← mul_assoc,H.zz,zero_mul,map_zero,smul_zero,neg_zero] at h₁ h₂ h₃ h₄ h₅
  have j := congrArg (fun v => f (Z*v)) H.zxz
  have k := congrArg (fun v => f (v*X)) H.zxz
  have l := congrArg (fun v => f (v*Z)) H.zxz
  simp only [mul_add,mul_sub,mul_smul_comm,add_mul,sub_mul,smul_mul_assoc,← mul_assoc,H.zz,
    H.zz_end,zero_mul,map_add,map_sub,map_smul,map_zero,h₁,h₂,h₃,h₄,h₅,smul_zero,sub_zero] at j k l
  exact ⟨j.symm,by linear_combination (norm := module) k,by linear_combination (norm := module) l⟩

lemma ontoX (hd : d ≠ 0) (ha : a-c*d ≠ 0) : Onto X Z X 3 := by
  suffices hh : Onto X Z (X + (0:ℂ) • Z) 3 by rwa [zero_smul,add_zero] at hh
  apply H.four_test
  intro G _ _ f hf
  obtain ⟨h₁,h₂,h₃⟩ := H.conditions f hf
  rw [mul_zero,mul_zero,add_zero,add_zero,one_smul] at h₂
  rw [mul_zero,add_zero] at h₃
  have hb := (smul_eq_zero.mp h₃).resolve_left hd
  rw [hb,smul_zero,add_zero] at h₁
  have hx : f (Z*X*X*X) = 0 :=
    (smul_eq_zero.mp (show (a-c*d) • f (Z*X*X*X) = 0 by
      linear_combination (norm := module) h₁ - c • h₂)).resolve_left ha
  rw [hx,smul_zero,add_zero] at h₂
  exact ⟨hx,hb,h₂⟩

omit H in
lemma special4 (J : Cubic X Z a 0 a 1) (ha : a ≠ 0) : Onto X Z (X+a⁻¹ • Z) 3 := by
  apply J.four_test
  intro G _ _ f hf
  obtain ⟨h₁,h₂,h₃⟩ := J.conditions f hf
  rw [zero_smul,add_zero,← smul_add,smul_eq_zero] at h₁
  rw [zero_mul,add_zero,one_smul,mul_inv_cancel₀ ha] at h₂
  rw [mul_inv_cancel₀ ha] at h₃
  have ht := h₁.resolve_left ha
  have hx : f (Z*X*X*X) = 0 := by linear_combination (norm := module) h₂ - ht
  rw [hx,zero_add] at ht
  exact ⟨hx,(smul_eq_zero.mp h₃).resolve_left (by norm_num),ht⟩

lemma nine_of_onto (hf : Forbidden a b c d) (ho : EventuallyOnto a b c d)
    (ht : T ∈ part X Z 1) (he : Onto X Z T 3) : Dead X Z 9 1 := by
  have hh := (he.cumulative ht (by decide : 3 ≤ 5)).trans H.rank4
  exact H.zero_after hf ho ht he (by decide : 3+2 ≤ 5) (by omega)

lemma nine (hf : Forbidden a b c d) (hd : d ≠ 0) (ha : a-c*d ≠ 0) : Dead X Z 9 1 :=
  H.nine_of_onto hf (fun h => ⟨3,h.ontoX hd ha⟩) (x_mem X Z) (H.ontoX hd ha)

lemma nine_rev (hf : Forbidden a b c d) (hb : b ≠ 0) (ha : a+c*b ≠ 0) : Dead X Z 9 1 :=
  dead_original (H.flip.nine hf.flip (neg_ne_zero.mpr hb) (by rwa [mul_neg,sub_neg_eq_add]))

end Cubic
end Graded


end
end G10
end QR3
end PU2
