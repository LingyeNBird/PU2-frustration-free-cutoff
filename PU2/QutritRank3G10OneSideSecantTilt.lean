module

public import PU2.QutritRank3G10OneSideSecantFive

@[expose] public section


/-!
# Two scalar obstructions at a chord

The first obstruction excludes a common missing X coordinate on U
and T. The second applies after all prolongable rows are binary.
Both obstructions are used with coefficients at finite endpoints.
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

def mass (d b p q i : ℂ) := (q-d*b)*(b*i-q)-(b-1)*b*(p-d*i)
def loadY (d b c p q r g i : ℂ) :=
  g*(b*i-q)*((c*i-r)*q+kap d c p r*b) - (b-1)*q*(p-d*i)*beta d b g i

def separates (a : ℂ) (f m : ℂ → ℂ) (i j : ℂ) : Prop :=
  f i * ((j-a)*m j) - f j * ((i-a)*m i) ≠ 0

def tiltTest (d b c p q r g i j : ℂ) : Prop :=
  separates (delta d b g) (loadY d b c p q r g) (mass d b p q) i j

lemma separates.cancel {a : ℂ} {f m : ℂ → ℂ} (he : separates a f m i j)
    (hi : ((i-a)*m i) • T = f i • U)
    (hj : ((j-a)*m j) • T = f j • U) : U = 0 := by
  apply Graded.Cubic.cancel_scale he
  linear_combination (norm := module) ((i-a)*m i) • hj - ((j-a)*m j) • hi

namespace Rows
variable (H : Rows X Y Z U V T L R S d b c p q r)
include H

lemma tilt_eq (ha : Tests X Y Z T L R S d b c p q r g i) (hu : U*X = 0) (ht : T*X = 0) :
    (beta d b g i * mass d b p q i) • (T*Y) = loadY d b c p q r g i • (U*Y) := by
  have hw : U*W X Y Z d b = U*Y := by
    rw [W,mul_sub,mul_sub,mul_smul_comm,mul_smul_comm,hu,H.uz,smul_zero,smul_zero,
      sub_zero,sub_zero]
  have hw' : T*W X Y Z d b = T*Y := by
    rw [W,mul_sub,mul_sub,mul_smul_comm,mul_smul_comm,ht,H.tz,smul_zero,smul_zero,
      sub_zero,sub_zero]
  obtain ⟨hr,hs⟩ := H.left_w
  have hh := TestPair.first ha
  rw [l₀_eq] at hh
  simp only [piRow,resRow,gamRow,poleRow,add_mul,sub_mul,smul_mul_assoc,hr,hs,H.lw,hw,hw',hu,ht,
    smul_zero] at hh
  unfold mass loadY
  linear_combination (norm := module) hh

lemma tilt (he : tiltTest d b c p q r g i j)
    (h₁ : Tests X Y Z T L R S d b c p q r g i)
    (h₂ : Tests X Y Z T L R S d b c p q r g j) (hu : U*X = 0) (ht : T*X = 0) :
    U*Y = 0 :=
  separates.cancel he (H.tilt_eq h₁ hu ht) (H.tilt_eq h₂ hu ht)

lemma binary_v (hz : V*Z = 0) :
    V*Y = d • (V*X) + c • (U*X) ∧
    (d*d-p) • (V*X) = (r-d*c) • (U*X) - (b-1) • (U*Y) := by
  have h₁ := H.vw
  rw [W,mul_sub,mul_sub,mul_smul_comm,mul_smul_comm,hz,smul_zero,sub_zero] at h₁
  have h₂ := H.vy
  rw [H.S_eq,sub_mul,add_mul,smul_mul_assoc,smul_mul_assoc,lam,mul_add,mul_smul_comm,
    mul_smul_comm,hz,smul_zero,add_zero] at h₂
  constructor
  · linear_combination (norm := module) h₁
  linear_combination (norm := module) h₂ - d • h₁

lemma binary_g (hz : V*Z = 0) (hw : G R S d b c p r g * W X Y Z d b = 0) :
    G R S d b c p r g * Y = d • (G R S d b c p r g * X) ∧
    G R S d b c p r g * lam X Z p q = p • (G R S d b c p r g * X) := by
  have hg : G R S d b c p r g * Z = 0 := by
    rw [H.residue_row,add_mul,smul_mul_assoc,smul_mul_assoc,hz,H.uz,smul_zero,smul_zero,add_zero]
  rw [W,mul_sub,mul_sub,mul_smul_comm,mul_smul_comm,hg,smul_zero,sub_zero,sub_eq_zero] at hw
  exact ⟨hw, by rw [lam,mul_add,mul_smul_comm,mul_smul_comm,hg,smul_zero,add_zero]⟩

lemma residual (ha : Tests X Y Z T L R S d b c p q r g i)
    (hz : V*Z = 0) (hw : G R S d b c p r g * W X Y Z d b = 0) :
    (beta d b g i * (p-d*i)) • high X Y Z T L R d b c p q r g =
      (g*((d*d-p)*(b*i-q)+c*d*(p-d*i))) • (G R S d b c p r g * X) -
        ((b*i-q)*beta d b g i) • low X Y Z T L R d b c p q g := by
  have hh := ha.expanded
  rw [(H.binary_g hz hw).1,(H.binary_g hz hw).2] at hh
  linear_combination (norm := module) hh

end Rows
end Secant


end
end G10
end QR3
end PU2
