module

public import PU2.QutritRank3G10OneSideSecantFirst

@[expose] public section


/-!
# The second test, separated into two binary coordinates

The coefficient called low is independent of the free coordinate
of L. The coefficient called high sees that coordinate with
coefficient −κ. At zero input the two tests form a linear pencil.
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

def low (X Y Z T L R : F) (d b c p q g : ℂ) :=
  (p • piRow R L T d b - d • shiftedΓ R L T d p q c g)*Y -
  (d • piRow R L T d b - shiftedΓ R L T d p q c g)*lam X Z p q

def high (X Y Z T L R : F) (d b c p q r g : ℂ) :=
  (r • piRow R L T d b - c • shiftedΓ R L T d p q c g)*Y -
  (b-1) • (piRow R L T d b * lam X Z p q)

def leadV (d b c p r g : ℂ) := (c*delta d b g-r)*p + kap d c p r*d
def leadU (d b c p q r g : ℂ) := (c*delta d b g-r)*q + kap d c p r*b

lemma Rows.residue_row (H : Rows X Y Z U V T L R S d b c p q r) (g : ℂ) :
    G R S d b c p r g = leadV d b c p r g • V + leadU d b c p q r g • U := by
  unfold G poleRow leadV leadU
  rw [H.R_eq,H.S_eq]
  module

lemma Tests.expanded (ha : Tests X Y Z T L R S d b c p q r g i) :
    beta d b g i • ((b*i-q) • low X Y Z T L R d b c p q g +
      (p-d*i) • high X Y Z T L R d b c p q r g) +
    g • ((b*i-q) • (G R S d b c p r g * lam X Z p q - d • (G R S d b c p r g * Y)) -
      (c*(p-d*i)) • (G R S d b c p r g * Y)) = 0 := by
  have hh := TestPair.second ha
  rw [residue,l₀_eq,l₁,l₂] at hh
  unfold low high
  simp only [sub_mul,smul_mul_assoc,add_mul] at hh ⊢
  linear_combination (norm := module) hh

namespace Rows
variable (H : Rows X Y Z U V T L R S d b c p q r)
include H

lemma low_fixed (g : ℂ) :
    low X Y Z T L R d b c p q g =
      -(d*c*g) • (R*Y) + (c*g) • (R*lam X Z p q) +
      (p-d*d-det d b p q) • (T*Y) + ((p-d*d)*r+p*(d*b-q)) • (T*X) := by
  have ht : T*lam X Z p q = p • (T*X) := by
    rw [lam,mul_add,mul_smul_comm,mul_smul_comm,H.tz,smul_zero,add_zero]
  have hl := H.ly
  rw [sub_mul] at hl
  unfold low piRow shiftedΓ gamRow det
  simp only [sub_mul,add_mul,smul_mul_assoc,ht]
  linear_combination (norm := module) (p-d*d) • hl


lemma components (hu : U = 0) (ht : T = 0) :
    V*W X Y Z d b = 0 ∧ L*W X Y Z d b = 0 ∧
    V*lam X Z p q = d • (V*Y) ∧ L*lam X Z p q = p • (V*Y) := by
  have hv := H.vy
  have hl := H.ly
  have hv' := H.vw
  have hl' := H.lw
  simp only [H.S_eq,H.R_eq,hu,ht,smul_zero,add_zero,sub_zero,zero_mul,smul_mul_assoc]
    at hv hl hv' hl'
  exact ⟨hv',hl',hv.symm,hl.symm⟩

lemma low_zero (hu : U = 0) (ht : T = 0) (g : ℂ) :
    low X Y Z T L R d b c p q g = 0 := by
  rw [H.low_fixed,H.R_eq,hu,ht]
  simp only [zero_mul,smul_zero,add_zero,smul_mul_assoc,(H.components hu ht).2.2.1]
  module

lemma high_zero (hu : U = 0) (ht : T = 0) (g : ℂ) :
    high X Y Z T L R d b c p q r g =
      (r*p-c*(d+c*g)*p) • (V*Y) - kap d c p r • (L*Y) := by
  unfold high piRow shiftedΓ gamRow kap
  rw [H.R_eq,hu,ht]
  simp only [sub_mul,add_mul,zero_mul,smul_zero,add_zero,smul_mul_assoc,
    (H.components hu ht).2.2.1,(H.components hu ht).2.2.2]
  module

lemma simple (hu : U = 0) (ht : T = 0)
    (I : End d b c p q r g s l i) (h₁ : Tests X Y Z T L R S d b c p q r g i) :
    beta d b g i • high X Y Z T L R d b c p q r g =
      (g*c*leadV d b c p r g) • (V*Y) := by
  have hh := h₁.expanded
  rw [H.low_zero hu ht,H.residue_row,hu,smul_zero,smul_zero,add_zero] at hh
  simp only [smul_mul_assoc,(H.components hu ht).2.2.1] at hh
  apply sub_eq_zero.mp
  apply Graded.Cubic.cancel_scale I.off
  linear_combination (norm := module) hh

lemma invert (J : Chord d b c p q r g s l i j) (hk : kap d c p r ≠ 0)
    (hv : leadV d b c p r g ≠ 0) (hu : U = 0) (ht : T = 0)
    (h₁ : Tests X Y Z T L R S d b c p q r g i)
    (h₂ : Tests X Y Z T L R S d b c p q r g j) : V*Y = 0 ∧ L*Y = 0 := by
  have a := H.simple hu ht J.one h₁
  have e := H.simple hu ht J.two h₂
  have hh : high X Y Z T L R d b c p q r g = 0 := by
    apply Graded.Cubic.cancel_scale (sub_ne_zero.mpr J.sep)
    unfold beta at a e
    linear_combination (norm := module) a - e
  rw [hh,smul_zero] at a
  have hy := Graded.Cubic.cancel_scale (mul_ne_zero (mul_ne_zero J.one.ng J.one.c_ne) hv) a.symm
  rw [H.high_zero hu ht,hy,smul_zero,zero_sub,neg_eq_zero] at hh
  exact ⟨hy,Graded.Cubic.cancel_scale hk hh⟩

end Rows
end Secant

end
end G10
end QR3
end PU2
