module

public import PU2.QutritRank3G10OneSideSecantTilt

@[expose] public section


/-!
# The fixed coefficients when W kills the residue

The normalization below uses only the pencil parameter g. On the
selected line the two tested quantities are fixed scalar multiples
of UX, regardless of the remaining free coordinate of L.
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

def pivotG (d b c p r a e : ℂ) :=
  a*((r-d*c)*e - (b-1)*(d*e-a*c)) + (d*d-p)*e*e

structure Response (d b c p q r g : ℂ) where
  uy : ℂ
  vx : ℂ
  tx : ℂ
  tw : ℂ
  eq₁ : leadU d b c p q r g * uy = d*leadU d b c p q r g - leadV d b c p r g*c
  eq₂ : (d*d-p)*vx = (r-d*c) - (b-1)*uy
  eq₃ : c*det d b p q*tx = (b*(d+c*g)-q)*(p*c+q*(uy-d))
  eq₄ : det d b p q*tw = (p-d*(d+c*g))*(p*c+q*(uy-d))

namespace Response

def make (hc : c ≠ 0) (hg : p ≠ d*d) (hd : det d b p q ≠ 0)
    (hu : leadU d b c p q r g ≠ 0) : Response d b c p q r g :=
  let y := (d*leadU d b c p q r g - leadV d b c p r g*c) / leadU d b c p q r g
  ⟨y, ((r-d*c) - (b-1)*y)/(d*d-p), (b*(d+c*g)-q)*(p*c+q*(y-d))/(c*det d b p q),
    (p-d*(d+c*g))*(p*c+q*(y-d))/det d b p q,
    mul_div_cancel₀ _ hu,mul_div_cancel₀ _ (sub_ne_zero.mpr hg.symm),
    mul_div_cancel₀ _ (mul_ne_zero hc hd),mul_div_cancel₀ _ hd⟩

variable (P : Response d b c p q r g)

def gx := leadV d b c p r g * P.vx + leadU d b c p q r g
def rx := p*P.vx+q
def ry := p*(d*P.vx+c)+q*P.uy
def base := -(d*c*g)*P.ry + (c*g)*(p*P.rx) +
  (p-d*d-det d b p q)*(P.tw+d*P.tx) + ((p-d*d)*r+p*(d*b-q))*P.tx

lemma gx_ne (ht : pivotG d b c p r (leadV d b c p r g) (leadU d b c p q r g) ≠ 0) :
    P.gx ≠ 0 := by
  intro hn
  apply ht
  unfold gx at hn
  unfold pivotG
  linear_combination (d*d-p)*leadU d b c p q r g * hn -
    leadV d b c p r g * leadU d b c p q r g * P.eq₂ +
    leadV d b c p r g * (b-1) * P.eq₁

def loadX (i : ℂ) := g*((d*d-p)*(b*i-q)+c*d*(p-d*i))*P.gx -
  (b*i-q)*beta d b g i*P.base

def test (i j : ℂ) := separates (delta d b g) P.loadX (fun e => p-d*e) i j

end Response

lemma Fixed.solve (H : Fixed X Y Z T P d b c p q g) (hc : c ≠ 0) (hd : det d b p q ≠ 0)
    {a e f : ℂ} (hp : P = f • Q) (he : c*det d b p q*a = (b*(d+c*g)-q)*f)
    (hf : det d b p q*e = (p-d*(d+c*g))*f) :
    T*X = a • Q ∧ T*Y = (e+d*a) • Q := by
  have h₁ := H.pi
  have h₂ := H.gam
  rw [hp] at h₁ h₂
  have h₃ := congrArg (fun t : ℂ => t • Q) he
  have h₄ := congrArg (fun t : ℂ => t • Q) hf
  unfold det at h₃ h₄ hd
  have hx : T*X = a • Q := by
    apply sub_eq_zero.mp
    apply Graded.Cubic.cancel_scale (mul_ne_zero hc hd)
    linear_combination (norm := module) q • h₁ - b • h₂ - h₃
  have hw : T*W X Y Z d b = e • Q := by
    apply sub_eq_zero.mp
    apply Graded.Cubic.cancel_scale hd
    linear_combination (norm := module) d • h₂ - p • h₁ - h₄
  rw [W,mul_sub,mul_sub,mul_smul_comm,mul_smul_comm,hx,H.tz,smul_zero,sub_zero] at hw
  exact ⟨hx, by linear_combination (norm := module) hw⟩

namespace Rows
variable (H : Rows X Y Z U V T L R S d b c p q r)
variable (A₀ : Response d b c p q r g)
include H

lemma response (hu : leadU d b c p q r g ≠ 0) (hg : p ≠ d*d)
    (hz : V*Z = 0) (hw : G R S d b c p r g * W X Y Z d b = 0) :
    U*Y = A₀.uy • (U*X) ∧ V*X = A₀.vx • (U*X) ∧
    G R S d b c p r g * X = A₀.gx • (U*X) := by
  have hh := (H.binary_g hz hw).1
  rw [H.residue_row,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,
    smul_mul_assoc,(H.binary_v hz).1] at hh
  have h₁ := congrArg (fun t : ℂ => t • (U*X)) A₀.eq₁
  have h₂ := congrArg (fun t : ℂ => t • (U*X)) A₀.eq₂
  have hy : U*Y = A₀.uy • (U*X) := by
    apply sub_eq_zero.mp
    apply Graded.Cubic.cancel_scale hu
    linear_combination (norm := module) hh - h₁
  have hx : V*X = A₀.vx • (U*X) := by
    have ht := (H.binary_v hz).2
    rw [hy] at ht
    apply sub_eq_zero.mp
    apply Graded.Cubic.cancel_scale (sub_ne_zero.mpr hg.symm)
    linear_combination (norm := module) ht - h₂
  refine ⟨hy,hx,?_⟩
  rw [H.residue_row,add_mul,smul_mul_assoc,smul_mul_assoc,hx,Response.gx]
  module


lemma baseline (J : Setup d b c p q r g s l) (hu : leadU d b c p q r g ≠ 0)
    (hz : V*Z = 0) (hw : G R S d b c p r g * W X Y Z d b = 0)
    (hf : Fixed X Y Z T (R*W X Y Z d b) d b c p q g) :
    low X Y Z T L R d b c p q g = A₀.base • (U*X) := by
  obtain ⟨hy,hx,_⟩ := H.response A₀ hu J.gap hz hw
  have h₁ : R*W X Y Z d b = (p*c+q*(A₀.uy-d)) • (U*X) := by
    rw [H.left_w.1,W,mul_sub,mul_sub,mul_smul_comm,mul_smul_comm,H.uz,hy]
    module
  obtain ⟨ht,ht'⟩ := hf.solve J.c_ne J.delta_ne h₁ A₀.eq₃ A₀.eq₄
  have hl : R*Z = 0 := by
    rw [H.R_eq,add_mul,smul_mul_assoc,smul_mul_assoc,hz,H.uz,smul_zero,smul_zero,add_zero]
  rw [H.low_fixed,lam,mul_add,mul_smul_comm,mul_smul_comm,hl,H.R_eq,ht,ht']
  simp only [add_mul,smul_mul_assoc,(H.binary_v hz).1,hy,hx]
  unfold Response.base Response.rx Response.ry
  module

lemma load (J : Setup d b c p q r g s l) (hu : leadU d b c p q r g ≠ 0)
    (hz : V*Z = 0) (hw : G R S d b c p r g * W X Y Z d b = 0)
    (hf : Fixed X Y Z T (R*W X Y Z d b) d b c p q g)
    (ha : Tests X Y Z T L R S d b c p q r g i) :
    (beta d b g i * (p-d*i)) • high X Y Z T L R d b c p q r g = A₀.loadX i • (U*X) := by
  rw [H.residual ha hz hw,(H.response A₀ hu J.gap hz hw).2.2,H.baseline A₀ J hu hz hw hf,
    Response.loadX]
  module

lemma block (J : Chord d b c p q r g s l i j) (hu : leadU d b c p q r g ≠ 0)
    (hz : V*Z = 0) (hw : G R S d b c p r g * W X Y Z d b = 0)
    (h₁ : Tests X Y Z T L R S d b c p q r g i)
    (h₂ : Tests X Y Z T L R S d b c p q r g j) (he : A₀.test i j) :
    U*X = 0 ∧ U*Y = 0 := by
  have hf := H.fixed J h₁ h₂ hw
  have hx := separates.cancel he (H.load A₀ J.one.toSetup hu hz hw hf h₁)
    (H.load A₀ J.one.toSetup hu hz hw hf h₂)
  exact ⟨hx,by rw [(H.response A₀ hu J.one.gap hz hw).1,hx,smul_zero]⟩

end Rows
end Secant

end
end G10
end QR3
end PU2
