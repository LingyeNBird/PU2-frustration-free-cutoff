module

public import PU2.QutritRank3G10OneSideSecantPencil

@[expose] public section


/-!
# The two pole tests without a rational function field

Compare a quadratic divided by (x−a) times an affine expression at
the two roots. The divided difference is affine in the sum and
product of the roots. At the special parameter it is a product of
two nonzero values, even for a double root.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Filter
namespace Secant
variable {a b c d e f g p q r i j k s l : ℂ}

def affine (M : ℂ → ℂ) : Prop := ∃ u v : ℂ, ∀ x, M x = u*x + v
def quadratic (F : ℂ → ℂ) : Prop := ∃ u v w : ℂ, ∀ x, F x = u*x^2 + v*x + w

variable {F M N : ℂ → ℂ}

lemma affine.of_values (he : ∀ x, M x = (M 1 - M 0)*x + M 0) : affine M := ⟨_,_,he⟩

lemma quadratic.of_values
    (he : ∀ x, F x = ((F 1+F (-1)-2*F 0)/2)*x^2 + ((F 1-F (-1))/2)*x + F 0) :
    quadratic F := ⟨_,_,_,he⟩

lemma quadratic.prod (hm : affine M) (hn : affine N) : quadratic fun x => M x * N x := by
  obtain ⟨u,v,hm⟩ := hm
  obtain ⟨w,t,hn⟩ := hn
  refine ⟨u*w,u*t+v*w,v*t,fun x => ?_⟩
  simp only [hm,hn]
  ring

lemma quadratic.sub (hm : quadratic M) (hn : quadratic N) : quadratic fun x => M x - N x := by
  obtain ⟨u,v,t,hm⟩ := hm
  obtain ⟨w,a,b,hn⟩ := hn
  refine ⟨u-w,v-a,t-b,fun x => ?_⟩
  simp only [hm,hn]
  ring

def pairAt (d r k a : ℂ) := k*(a-d)/(r*a-k)

def diff (u v w y z a S P : ℂ) :=
  (u*(z-a*y)-v*y)*P + (u*(-a*z)-w*y)*S + (v*(-a*z)-w*(z-a*y))

lemma cross_formula (u v w y z a i j : ℂ) :
    (u*i^2+v*i+w)*((j-a)*(y*j+z)) - (u*j^2+v*j+w)*((i-a)*(y*i+z)) =
      (i-j) * diff u v w y z a (i+j) (i*j) := by
  unfold diff
  ring

lemma diff_at_pole (u v w y z a j : ℂ) :
    diff u v w y z a (a+j) (a*j) = -(u*a^2+v*a+w)*(y*j+z) := by
  unfold diff
  ring

lemma pole_test (h : r*a-k ≠ 0) (hf : quadratic F) (hm : affine M)
    (hn : F a ≠ 0) (ht : M (pairAt d r k a) ≠ 0) :
    ∀ᶠ t in cofinite, ∀ i j : ℂ, i ≠ j → i+j = d+t*r → i*j = t*k → separates a F M i j := by
  obtain ⟨u,v,w,hf⟩ := hf
  obtain ⟨y,z,hm⟩ := hm
  let t := a*(a-d)/(r*a-k)
  have hs : d+t*r = a + pairAt d r k a := by
    unfold t pairAt
    apply mul_right_cancel₀ h
    rw [add_mul,add_mul,mul_right_comm _ r,div_mul_cancel₀ _ h,div_mul_cancel₀ _ h]
    ring
  have hp : t*k = a * pairAt d r k a := by unfold t pairAt; ring
  have hh : Scalar fun t => diff u v w y z a (d+t*r) (t*k) := by
    unfold diff
    exact (((Scalar.const _).mul (Scalar.param.mul (Scalar.const k))).add
      ((Scalar.const _).mul ((Scalar.const d).add (Scalar.param.mul (Scalar.const r))))).add
      (Scalar.const _)
  have ne : diff u v w y z a (d+t*r) (t*k) ≠ 0 := by
    rw [hs,hp,diff_at_pole,← hf,← hm]
    exact mul_ne_zero (neg_ne_zero.mpr hn) ht
  filter_upwards [hh.generic_ne ne] with t' he i j hi h₁ h₂
  rw [separates,hf,hf,hm,hm,cross_formula,h₁,h₂]
  exact mul_ne_zero (sub_ne_zero.mpr hi) he


def tag (d b c p q i : ℂ) := (d*d-p)*(b*i-q)+c*d*(p-d*i)

lemma tilt_generic (h : (r-c*s)*delta d b g - kap d c p r ≠ 0) (hg : g ≠ 0)
    (ht : b*delta d b g-q ≠ 0) (hu : leadU d b c p q r g ≠ 0)
    (hm : mass d b p q (pairAt d (r-c*s) (kap d c p r) (delta d b g)) ≠ 0) :
    ∀ᶠ t in cofinite, ∀ i j : ℂ, i ≠ j → i+j = d+t*(r-c*s) → i*j = t*kap d c p r →
      tiltTest d b c p q r g i j := by
  apply pole_test h _ _ _ hm
  · unfold loadY
    apply quadratic.sub
    · apply quadratic.prod <;> apply affine.of_values <;> intro x <;> ring
    apply quadratic.prod <;> apply affine.of_values <;> intro x <;> first | (unfold beta; ring) | ring
  · apply affine.of_values
    intro x
    unfold mass
    ring
  unfold loadY beta
  rw [sub_self,mul_zero,sub_zero]
  exact mul_ne_zero (mul_ne_zero hg ht) hu

lemma Response.generic (P : Response d b c p q r g) (h : (r-c*s)*delta d b g - kap d c p r ≠ 0)
    (hg : g ≠ 0) (ht : tag d b c p q (delta d b g) ≠ 0) (hu : P.gx ≠ 0)
    (hm : p-d*pairAt d (r-c*s) (kap d c p r) (delta d b g) ≠ 0) :
    ∀ᶠ t in cofinite, ∀ i j : ℂ, i ≠ j → i+j = d+t*(r-c*s) → i*j = t*kap d c p r →
      P.test i j := by
  apply pole_test (M := fun x => p-d*x) h _ _ _ hm
  · unfold loadX
    apply quadratic.sub
    · apply quadratic.prod <;> apply affine.of_values <;> intro x <;> ring
    simp only [mul_assoc]
    apply quadratic.prod <;> apply affine.of_values <;> intro x <;> first | (unfold beta; ring) | ring
  · exact ⟨-d,p,fun x => by ring⟩
  unfold loadX beta
  rw [sub_self,mul_zero,zero_mul,sub_zero]
  exact mul_ne_zero (mul_ne_zero hg ht) hu

end Secant

end
end G10
end QR3
end PU2
