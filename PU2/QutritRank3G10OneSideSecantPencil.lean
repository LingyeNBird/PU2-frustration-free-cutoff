module

public import PU2.QutritRank3G10OneSideSecantSix

@[expose] public section


/-!
# Finite exceptions on projective lines

A pair of independent affine coordinates avoids each fixed point
and the zeros of a nontrivial binary quadratic outside a finite set.
The elementary three-value identity also covers constant second
coordinates.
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

lemma generic {F : ℂ → ℂ} (hf : Scalar F) (h : (∀ t, F t = 0) → False) :
    ∀ᶠ t in cofinite, F t ≠ 0 := by
  obtain ⟨t,ht⟩ := not_forall.mp h
  exact hf.generic_ne ht

lemma generic_ne (a : ℂ) : ∀ᶠ t in cofinite, t ≠ a := by
  have hf := (Scalar.param.sub (Scalar.const a)).generic_ne
    (u := a+1) (show a+1-a ≠ 0 by simp)
  exact hf.mono fun _ ht => sub_ne_zero.mp ht

lemma generic_affine (h : a ≠ 0 ∨ b ≠ 0) :
    ∀ᶠ t in cofinite, a*t + b ≠ 0 := by
  apply generic (((Scalar.const a).mul Scalar.param).add (Scalar.const b))
  intro he
  have h₀ := he 0
  have h₁ := he 1
  rcases h with hn|hn
  · apply hn
    linear_combination h₁ - h₀
  exact hn (by simpa using h₀)

def Pencil (F G : ℂ → ℂ) : Prop :=
  ∃ a b c d : ℂ, a*d-b*c ≠ 0 ∧ (∀ x, F x = a*x+b) ∧ (∀ x, G x = c*x+d)

namespace Pencil
variable {F G : ℂ → ℂ}
variable (H : Pencil F G)
include H

lemma lin (h : p ≠ 0 ∨ q ≠ 0) : ∀ᶠ x in cofinite, p * F x + q * G x ≠ 0 := by
  obtain ⟨a,b,c,d,hd,hf,hg⟩ := H
  have he : p*a+q*c ≠ 0 ∨ p*b+q*d ≠ 0 := by
    by_contra! hh
    rcases h with hp|hq
    · apply mul_ne_zero hp hd
      linear_combination d * hh.1 - c * hh.2
    apply mul_ne_zero hq hd
    linear_combination a * hh.2 - b * hh.1
  filter_upwards [generic_affine he] with x hx
  rw [hf,hg]
  intro he'
  apply hx
  linear_combination he'

lemma fst : ∀ᶠ x in cofinite, F x ≠ 0 := by
  simpa only [one_mul,zero_mul,add_zero] using H.lin (p := 1) (q := 0) (.inl one_ne_zero)

lemma snd : ∀ᶠ x in cofinite, G x ≠ 0 := by
  simpa only [one_mul,zero_mul,zero_add] using H.lin (p := 0) (q := 1) (.inr one_ne_zero)

lemma quad (A B C : ℂ) (hn : A ≠ 0) :
    ∀ᶠ x in cofinite, A * F x ^ 2 + B * F x * G x + C * G x ^ 2 ≠ 0 := by
  obtain ⟨a,b,c,d,hd,hf,hg⟩ := H
  simp only [hf,hg]
  have hu := ((Scalar.const a).mul Scalar.param).add (Scalar.const b)
  have hv := ((Scalar.const c).mul Scalar.param).add (Scalar.const d)
  apply generic ((((Scalar.const A).mul (hu.pow 2)).add (((Scalar.const B).mul hu).mul hv)).add
    ((Scalar.const C).mul (hv.pow 2)))
  intro he
  apply mul_ne_zero (mul_ne_zero two_ne_zero hn) (pow_ne_zero 2 hd)
  linear_combination (d^2-c*d) * he 1 + (d^2+c*d) * he (-1) + 2*(c^2-d^2) * he 0

lemma lift {P : ℂ → Prop} (ha : ∀ᶠ x in cofinite, P x) :
    ∀ᶠ x in cofinite, P (F x/G x) := by
  have hs : {t | ¬P t}.Finite := ha
  have he : ∀ᶠ x in cofinite, ∀ t ∈ {t | ¬P t}, 1 * F x + (-t) * G x ≠ 0 :=
    (eventually_all_finite hs).mpr fun _ _ => H.lin (.inl one_ne_zero)
  filter_upwards [H.snd,he] with x hx hh
  by_contra hn
  apply hh _ hn
  rw [one_mul,neg_mul,div_mul_cancel₀ _ hx,add_neg_cancel]

lemma transform (ht : p*s-q*r ≠ 0) :
    Pencil (fun x => p * F x + q * G x) (fun x => r * F x + s * G x) := by
  obtain ⟨a,b,c,d,hd,hf,hg⟩ := H
  refine ⟨p*a+q*c,p*b+q*d,r*a+s*c,r*b+s*d,?_,?_,?_⟩
  · rw [show (p*a+q*c)*(r*b+s*d)-(p*b+q*d)*(r*a+s*c) = (p*s-q*r)*(a*d-b*c) by ring]
    exact mul_ne_zero ht hd
  · intro x
    simp only [hf,hg]; ring
  intro x
  simp only [hf,hg]; ring

end Pencil

lemma succ_pencil (h : det d b p q ≠ 0) :
    Pencil (fun t => b*t-q) (fun t => p-d*t) := by
  refine ⟨b,-q,-d,p,?_,fun _ => by ring,fun _ => by ring⟩
  rwa [show b*p - -q * -d = det d b p q by unfold det; ring]

lemma good_minors (hd : det d b p q ≠ 0) (hp : p ≠ d*d) (c r : ℂ) :
    ∀ᶠ x in cofinite, minors d b c p q r x ≠ 0 := by
  filter_upwards [(succ_pencil hd).quad (p-d*d) (r-d*(b-1)-c*d) (-(c*(b-1)))
    (sub_ne_zero.mpr hp)] with x hx
  intro he
  apply hx
  unfold minors det at he
  linear_combination he

lemma inv_generic {P : ℂ → Prop} (ha : ∀ᶠ x in cofinite, P x) :
    ∀ᶠ x in cofinite, P x⁻¹ := by
  have hh : Pencil (fun _ => 1) (fun x => x) :=
    ⟨0,1,1,0,by norm_num,fun _ => by ring,fun _ => by ring⟩
  simpa only [one_div] using hh.lift ha

end Secant


end
end G10
end QR3
end PU2
