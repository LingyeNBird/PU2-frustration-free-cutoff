module

public import PU2.QutritRank3G10OneSideB1Fifth
public import PU2.QutritRank3G10OneSideB1Cubic

@[expose] public section


/-!
# The vanishing calculation for d = 0

In the exceptional chart the cubic eliminates xxzx. Appending y
then annihilates x⁵. A direct induction on suffix lengths gives
the eight-letter assertion in the actual word algebra.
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

def After (X Z : F) (n : ℕ) (U : F) : Prop := ∀ W ∈ part X Z n, U*W = 0

namespace After

lemma of_zero (hu : U = 0) : After X Z n U := fun _ _ => by rw [hu,zero_mul]

lemma step (hx : After X Z n (U*X)) (hz : After X Z n (U*Z)) : After X Z (n+1) U := by
  intro W hw
  obtain ⟨A,ha,B,hb,rfl⟩ := split_start hw
  rw [mul_add,← mul_assoc,← mul_assoc U Z,hx A ha,hz B hb,zero_add]

lemma add (hu : After X Z n U) (hv : After X Z n V) : After X Z n (U+V) :=
  fun _ hw => by rw [add_mul,hu _ hw,hv _ hw,zero_add]

lemma sub (hu : After X Z n U) (hv : After X Z n V) : After X Z n (U-V) :=
  fun _ hw => by rw [sub_mul,hu _ hw,hv _ hw,sub_self]

lemma smul (hu : After X Z n U) (c : ℂ) : After X Z n (c • U) :=
  fun _ hw => by rw [smul_mul_assoc,hu _ hw,smul_zero]

lemma left (hu : After X Z n U) (A : F) : After X Z n (A*U) :=
  fun _ hw => by rw [mul_assoc,hu _ hw,mul_zero]

lemma next (hu : After X Z n U) : After X Z (n+1) U := by
  intro W hw
  obtain ⟨A,ha,B,hb,rfl⟩ := split_end hw
  rw [mul_add,← mul_assoc,← mul_assoc U B,hu A ha,hu B hb,zero_mul,zero_mul,zero_add]

lemma append (hu : After X Z (n+1) U) (hv : V ∈ part X Z 1) : After X Z n (U*V) :=
  fun _ hw => by rw [mul_assoc,hu _ (add_start hv hw)]

lemma dead (hx : After X Z n X) (hz : After X Z n Z) : Dead X Z (n+1) 1 := by
  have hh := step (U := 1) (by rwa [one_mul] : After X Z n (1*X)) (by rwa [one_mul])
  apply dead_of_words
  exact fun _ he => (one_mul _).symm.trans (hh _ (word_mem he))

end After

namespace Cubic
variable {a b c : ℂ} (H : Cubic X Z a b c 0)
include H

lemma raw : Z*X*Z = a • (X*X*X) + b • (X*X*Z) + c • (X*Z*X) := by
  simpa only [zero_smul,sub_zero] using H.zxz

lemma eliminate (he : a+b*c = 0) (hc : c ≠ 0) : X*X*Z*X = b • (X*X*X*X) := by
  have h₁ := congrArg (fun u => u*Z) H.raw
  have h₂ := congrArg (fun u => X*u) H.raw
  simp only [add_mul,smul_mul_assoc,mul_add,mul_smul_comm,← mul_assoc,H.zz_end,
    smul_zero,add_zero] at h₁ h₂
  rw [eq_neg_of_add_eq_zero_left he] at h₁ h₂
  apply sub_eq_zero.mp
  apply cancel_scale (mul_ne_zero hc hc)
  linear_combination (norm := module) -h₁ - c • h₂

lemma alternate (he : a+b*c = 0) (hc : c ≠ 0) : X*Z*X*Z = b • (X*X*X*Z) := by
  have hh := congrArg (fun u => X*u) H.raw
  simp only [mul_add,mul_smul_comm,← mul_assoc,H.eliminate he hc] at hh
  rw [eq_neg_of_add_eq_zero_left he] at hh
  linear_combination (norm := module) hh

lemma zero8 (he : a+b*c = 0) (hc : c ≠ 0)
    (h₅ : X*X*X*X*X = 0) : Dead X Z 8 1 := by
  have h₄z : X*X*X*X*Z*X = 0 := by
    have hh := congrArg (fun U => X*X*U) (H.eliminate he hc)
    simpa only [mul_smul_comm,← mul_assoc,h₅,zero_mul,smul_zero] using hh
  have h₃z : X*X*X*Z*X = 0 := by
    have hh := congrArg (fun U => X*U) (H.eliminate he hc)
    simpa only [mul_smul_comm,← mul_assoc,h₅,smul_zero] using hh
  have h₄ : After X Z 2 (X*X*X*X) := After.step (.of_zero h₅)
    (.step (.of_zero h₄z) (.of_zero (H.zz_end _)))
  have h₃ : After X Z 3 (X*X*X) := After.step h₄ (.step (.of_zero h₃z) (.of_zero (H.zz_end _)))
  have h₂z : After X Z 3 (X*X*Z) := After.step (by rw [H.eliminate he hc]; exact h₄.smul _)
    (.of_zero (H.zz_end _))
  have h₂ := After.step h₃ h₂z
  have ht : After X Z 5 (X*Z*X) := After.step
    (by rw [mul_assoc _ X X]; exact h₂.left _)
    (by rw [H.alternate he hc]; exact (h₃.next.next.append (z_mem _ _)).smul _)
  have hx : After X Z 7 X := After.step h₂.next.next (After.step ht (.of_zero (H.zz_end _)))
  have hz : After X Z 7 Z := by
    apply After.step _ (.of_zero H.zz)
    apply After.step (by rw [mul_assoc]; exact h₂.next.left _)
    rw [H.raw]
    exact ((h₃.next.next.smul _).add (h₂z.next.next.smul _)).add (ht.smul _)
  exact After.dead hx hz

end Cubic
end Graded


open Module QSkew Graded
variable {F : Type} [Ring F] [Algebra ℂ F] {X Y Z : F}
variable {E : Axes z} {a b c d e p q r : ℂ}


lemma fifth_zero (H : Cubic X Z a b e 0) (he : a+b*e = 0) (hc : c ≠ 0) (hb : b ≠ 0)
    (hj : e ≠ 0) (hxy : X*Y = quad X Z 0 1 c) : X*X*X*X*X = 0 := by
  have ht := H.eliminate he hj
  have hh := congrArg (fun u => u*Y) ht
  simp only [quad,zero_smul,one_smul,zero_add] at hxy
  rw [mul_assoc _ X Y,smul_mul_assoc,mul_assoc (X*X*X) X Y,hxy] at hh
  have hw := congrArg (fun u => X*u) ht
  simp only [mul_smul_comm,← mul_assoc] at hw
  simp only [mul_add,mul_smul_comm,← mul_assoc,H.zz_end,zero_mul,smul_zero,add_zero,ht,hw,
    smul_mul_assoc] at hh
  apply Cubic.cancel_scale (mul_ne_zero (mul_ne_zero hb hc) hb)
  linear_combination (norm := module) -hh

theorem BOne.zero8 (D : BOne h z E 0 c a b e) (he : a+b*e = 0) :
    Dead (gen h E.x) (gen h z) 8 1 := by
  have h₁ : b*e ≠ 0 := (eq_neg_of_add_eq_zero_right he).trans_ne (neg_ne_zero.mpr D.a_ne)
  have hb := left_ne_zero_of_mul h₁
  have hj := right_ne_zero_of_mul h₁
  exact D.cubic.zero8 he hj (fifth_zero D.cubic he D.c_ne hb hj D.equations.2.1)

end
end G10
end QR3
end PU2
