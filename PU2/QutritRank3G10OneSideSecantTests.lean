module

public import PU2.QutritRank3G10OneSideSecantAdjugate

@[expose] public section


/-!
# Endpoint tests (53) and (54), without division

Eliminate the two coordinates of the remaining binary letter by
the adjugate formula. Homogeneous coefficients avoid division by
bi−q, which is important when the second endpoint is fixed.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module QSkew
namespace Secant
variable {F : Type} [Ring F] [Algebra ℂ F] {X Y Z A B M N L U V T K O C R S P Q : F}
variable {d b c p q r g s l i j k : ℂ}

def piRow (R L T : F) (d b : ℂ) := R - d • L - b • T
def gamRow (R L T : F) (d p q : ℂ) := d • R - p • L - q • T
def poleRow (R S : F) (d c p r i : ℂ) := (c*i-r) • R + kap d c p r • S
def resRow (R S L T : F) (d b c p q r g i : ℂ) :=
  beta d b g i • gamRow R L T d p q + g • poleRow R S d c p r i

def l₀ (d b p q i : ℂ) := det d b p q - (p-d*i)
def l₁ (d b c p q i : ℂ) := d*(b*i-q)+c*(p-d*i)
def l₂ (d b p q r i : ℂ) := p*(b*i-q)+r*(p-d*i)

lemma l₀_eq (d b p q i : ℂ) : l₀ d b p q i = d*(b*i-q)+(b-1)*(p-d*i) := by
  unfold l₀ det
  ring

structure TestPair (X Y Z P Q : F) (d b c p q r i : ℂ) : Prop where
  first : l₀ d b p q i • (P*W X Y Z d b) = (b*i-q) • (Q*W X Y Z d b)
  second : (l₂ d b p q r i • P - l₁ d b c p q i • Q)*Y =
    (l₀ d b p q i • P - (b*i-q) • Q) * lam X Z p q

namespace Section
variable (H : Section X Y Z B K d b c p q r g i)
include H

lemma pi_form :
    beta d b g i • piRow (B*Y*Y) (B*Y*X) (B*Y*Z) d b =
      l₁ d b c p q i • (K*Z*X) - (b*i-q) • (K*Z*Y) := by
  have hh := congrArg (fun u => u*W X Y Z d b) H.x_sec
  rw [smul_mul_assoc,H.laws.x_law,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,
    (split_of H.laws H.bz).pair.1,smul_zero,zero_add] at hh
  simp only [W,mul_sub,mul_smul_comm,H.laws.square,smul_zero,sub_zero] at hh
  unfold piRow l₁
  linear_combination (norm := module) -hh

lemma res_form :
    resRow (B*Y*Y) (B*X*Y) (B*Y*X) (B*Y*Z) d b c p q r g i =
      l₂ d b p q r i • (K*Z*X) - l₀ d b p q i • (K*Z*Y) := by
  have h₁ := congrArg (fun u => u*lam X Z p q) H.x_sec
  have h₂ := congrArg (fun u => u*Y) H.y_sec
  rw [smul_mul_assoc,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,
    ← (split_of H.laws H.bz).pair.2] at h₁
  have h₃ : K*Y*Y = K*Z*Y + K*X*lam X Z p q + r • (K*Z*X) := by
    rw [H.laws.y_row,lam,mul_add,mul_smul_comm,mul_smul_comm,add_assoc (K*Z*Y)]
  rw [smul_mul_assoc,h₃,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc] at h₂
  simp only [lam,mul_add,mul_smul_comm,H.laws.square,smul_zero,add_zero] at h₁ h₂
  unfold resRow gamRow poleRow l₂ l₀
  unfold alpha gamma beta at *
  linear_combination (norm := module) h₁ - h₂

lemma tests : TestPair X Y Z (beta d b g i • piRow (B*Y*Y) (B*Y*X) (B*Y*Z) d b)
    (resRow (B*Y*Y) (B*X*Y) (B*Y*X) (B*Y*Z) d b c p q r g i) d b c p q r i := by
  rw [H.pi_form,H.res_form]
  have hh := (split_of H.laws (H.laws.square K)).pair
  constructor
  · simp only [sub_mul,smul_mul_assoc,hh.1,smul_zero]
    module
  simp only [sub_mul,smul_mul_assoc,hh.2]
  module

end Section


lemma Section.clear_zero (H : Section X Y Z B K d b c p q r g i)
    (J : End d b c p q r g s l i) (hb : B = 0) :
    K*Z*X = 0 ∧ K*Z*Y = 0 := by
  have h₁ := H.pi_form
  have h₂ := H.res_form
  simp only [hb,zero_mul,piRow,resRow,gamRow,poleRow,smul_zero,sub_zero,add_zero] at h₁ h₂
  have ht : (b*i-q) * l₂ d b p q r i - l₁ d b c p q i * l₀ d b p q i ≠ 0 := J.terminal
  constructor
  · apply Graded.Cubic.cancel_scale ht
    linear_combination (norm := module) l₀ d b p q i • h₁ - (b*i-q) • h₂
  apply Graded.Cubic.cancel_scale ht
  linear_combination (norm := module) l₂ d b p q r i • h₁ - l₁ d b c p q i • h₂

lemma Section.clear_last (H : Section X Y Z B K d b c p q r g i)
    (J : End d b c p q r g s l i) (hb : B = 0) (hc : K*Z = 0) :
    K*X = 0 ∧ K*Y = 0 := by
  have h₁ := H.x_sec
  have h₂ := H.y_sec
  simp only [hb,hc,zero_mul,smul_zero,add_zero] at h₁ h₂
  exact ⟨Graded.Cubic.cancel_scale J.off h₁,Graded.Cubic.cancel_scale J.off h₂⟩

end Secant

end
end G10
end QR3
end PU2
