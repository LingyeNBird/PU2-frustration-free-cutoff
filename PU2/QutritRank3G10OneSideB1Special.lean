module

public import PU2.QutritRank3G10OneSideB1Four

@[expose] public section


/-!
# The exceptional chart A = C, D₀ = 0

Without generic points or division by parameters, test the degree-six
quotient by all left x multiples. The cubic forces the third and
fifth letters while the square fixes the even positions. The last
cubic then kills all remaining coordinates.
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
variable {a : ℂ} (H : Cubic X Z a 0 a 1)
include H

lemma spec_eq : Z*X*Z = a • (X*X*X) + a • (X*Z*X) - Z*X*X := by
  simpa only [zero_smul,add_zero,one_smul] using H.zxz

variable {G : Type} [AddCommGroup G] [Module ℂ G] {f : F →ₗ[ℂ] G}

lemma third (hf : ∀ A ∈ part X Z 5, f (X*A) = 0) (hu : U ∈ part X Z 3) :
    f (Z*X*Z*U) = -f (Z*X*X*U) := by
  have hx := x_mem X Z
  have hz := z_mem X Z
  have h₁ := hf _ (product (product hx hx) hu)
  have h₂ := hf _ (product (product hz hx) hu)
  simp only [← mul_assoc] at h₁ h₂
  rw [H.spec_eq,sub_mul,add_mul,smul_mul_assoc,smul_mul_assoc,map_sub,map_add,map_smul,
    map_smul,h₁,h₂,smul_zero,zero_add,zero_sub]

lemma fourth (hf : ∀ A ∈ part X Z 5, f (X*A) = 0) (hu : U ∈ part X Z 2) :
    f (Z*X*X*Z*U) = 0 := by
  have hh := H.third hf (add_start (z_mem X Z) hu)
  rwa [← mul_assoc,← mul_assoc (Z*X*X),H.zz_end,zero_mul,map_zero,eq_comm,neg_eq_zero] at hh

lemma fifth (hf : ∀ A ∈ part X Z 5, f (X*A) = 0) (hu : U ∈ part X Z 1) :
    f (Z*X*X*X*Z*U) = -((1+a) • f (Z*X*X*X*X*U)) := by
  have hx := x_mem X Z
  have hz := z_mem X Z
  have h₁ := H.third hf (triple_mem hx hz hu)
  have h₂ := H.third hf (triple_mem hx hx hu)
  have h₃ := H.fourth hf (product hx hu)
  have h₄ := congrArg (fun A => f (Z*X*A*U)) H.spec_eq
  simp only [mul_add,mul_sub,add_mul,sub_mul,mul_smul_comm,smul_mul_assoc,← mul_assoc,
    map_add,map_sub,map_smul] at h₁ h₂ h₃ h₄
  rw [h₂,h₃] at h₄
  linear_combination (norm := module) h₁ - h₄

lemma last_two (hf : ∀ A ∈ part X Z 5, f (X*A) = 0) (ha : a ≠ 0) (he : 1+a ≠ 0) :
    f (Z*X*X*X*X*X) = 0 ∧ f (Z*X*X*X*X*Z) = 0 ∧ f (Z*X*X*X*Z*X) = 0 := by
  have hx := x_mem X Z
  have hz := z_mem X Z
  have h₁ := H.fifth hf hx
  have h₂ := H.fifth hf hz
  rw [H.zz_end,map_zero,eq_comm,neg_eq_zero,smul_eq_zero] at h₂
  have h₃ := H.fourth hf (product hx hz)
  have h₄ := H.fourth hf (product hx hx)
  simp only [← mul_assoc] at h₃ h₄
  have h₅ := congrArg (fun U => f (Z*X*X*U)) H.spec_eq
  simp only [mul_add,mul_sub,mul_smul_comm,← mul_assoc,map_add,map_sub,map_smul,h₁,h₃,h₄] at h₅
  have hu : f (Z*X*X*X*X*X) = 0 :=
    (smul_eq_zero.mp (show (a*a) • f (Z*X*X*X*X*X) = 0 by
      linear_combination (norm := module) h₅)).resolve_left (mul_ne_zero ha ha)
  exact ⟨hu,h₂.resolve_left he,by rw [h₁,hu,smul_zero,neg_zero]⟩


theorem six_onto (ha : a ≠ 0) (he : 1+a ≠ 0) : Onto X Z X 5 := by
  apply test_onto
  intro G _ _ f hf B hb
  obtain ⟨h₁,h₂,h₃⟩ := H.last_two hf ha he
  have h₄ := H.fourth hf (product (x_mem X Z) (x_mem X Z))
  simp only [← mul_assoc] at h₄
  have hh (U : F) (hu : U ∈ part X Z 3) : f (Z*X*X*U) = 0 := by
    obtain ⟨i,j,k,l,rfl⟩ := H.three _ hu
    simp only [mul_add,mul_smul_comm,← mul_assoc,map_add,map_smul,h₁,h₂,h₃,h₄,smul_zero,add_zero]
  obtain ⟨C,hc,D,hd,rfl⟩ := split_start hb
  rw [map_add,hf _ hc,zero_add]
  obtain ⟨A,ha',B,_,rfl⟩ := split_start hd
  rw [mul_add,← mul_assoc Z Z,H.zz,zero_mul,add_zero,← mul_assoc]
  obtain ⟨U,hu,V,hv,rfl⟩ := split_start ha'
  rw [mul_add,← mul_assoc,← mul_assoc (Z*X) Z,map_add,H.third hf hv,hh U hu,hh V hv,
    neg_zero,add_zero]

theorem special9 (hf : Forbidden a 0 a 1) (ha : a ≠ 0) (he : 1+a ≠ 0) : Dead X Z 9 1 :=
  H.nine_of_onto hf (fun J => ⟨5,J.six_onto ha he⟩)
    (Submodule.add_mem _ (x_mem X Z) (Submodule.smul_mem _ _ (z_mem X Z))) (H.special4 ha)

end Cubic
end Graded

end
end G10
end QR3
end PU2
