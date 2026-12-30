module

public import PU2.QutritRank3G10OneSideSecantPole

@[expose] public section


/-!
# Moving endpoints of a chord

As the reciprocal slope t varies, the equation for either endpoint
is affine in t. No fixed endpoint solves that equation throughout
the pencil. This allows simultaneous avoidance of any finite list.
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

def rootRel (d r k t x : ℂ) := (k-r*x)*t + x*(x-d) = 0

lemma root_of_sum {t : ℂ} (hs : i+j = d+t*r) (hp : i*j = t*k) :
    rootRel d r k t i := by
  unfold rootRel
  linear_combination i * hs - hp

lemma generic_roots (d r : ℂ) (hk : k ≠ 0) :
    ∀ᶠ t in cofinite, ∃ i j : ℂ, i ≠ j ∧ i+j = d+t*r ∧ i*j = t*k := by
  have hh := ((Scalar.const d).add (Scalar.param.mul (Scalar.const r))).pow 2
  have hn : ∀ᶠ t in cofinite, (d+t*r)^2 - 4*t*k ≠ 0 := by
    apply generic (hh.sub (((Scalar.const 4).mul Scalar.param).mul (Scalar.const k)))
    intro he
    have hd : d = 0 := by
      have h₀ : d^2 = 0 := by simpa using he 0
      exact sq_eq_zero_iff.mp h₀
    subst d
    apply hk
    linear_combination (-1/8 : ℂ) * he 1 + (1/8 : ℂ) * he (-1)
  filter_upwards [hn] with t ht
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq ((d+t*r)^2 - 4*t*k) (by decide : 0 < 2)
  refine ⟨(d+t*r+w)/2,(d+t*r-w)/2,?_,by ring,?_⟩
  · intro h₀
    have he : w = 0 := by linear_combination h₀
    apply ht
    rw [← hw,he]; ring
  linear_combination (-1/4 : ℂ) * hw

lemma generic_ends (hk : k ≠ 0) (hr : k-r*d ≠ 0) {P : ℂ → Prop}
    (hm : ∀ᶠ x in cofinite, P x) :
    ∀ᶠ t in cofinite, ∀ x, rootRel d r k t x → P x := by
  have hs : {x | ¬P x}.Finite := hm
  have he : ∀ᶠ t in cofinite, ∀ x ∈ {x | ¬P x}, (k-r*x)*t + x*(x-d) ≠ 0 := by
    apply (eventually_all_finite hs).mpr
    intro x _
    apply generic_affine
    by_cases hx : x = 0
    · left; simpa [hx] using hk
    by_cases hd : x = d
    · left; rwa [hd]
    exact Or.inr (mul_ne_zero hx (sub_ne_zero.mpr hd))
  filter_upwards [he] with t ht x hx
  exact of_not_not fun h₀ => ht x h₀ hx

structure Coeff (d b c p q r : ℂ) : Prop where
  hc : c ≠ 0
  gap : p ≠ d*d
  hd : det d b p q ≠ 0
  hb : b ≠ 1
  hk : kap d c p r ≠ 0

structure Dir (d b c p q r g s : ℂ) : Prop extends Coeff d b c p q r where
  ng : g ≠ 0
  hp : p - d*s ≠ 0
  chord : p - d*s + g*(q-b*s) = 0
  hv : leadV d b c p r g ≠ 0
  hu : leadU d b c p q r g ≠ 0
  pivot : pivotG d b c p r (leadV d b c p r g) (leadU d b c p q r g) ≠ 0
  move : (r-c*s)*delta d b g-kap d c p r ≠ 0
  atPole : b*delta d b g-q ≠ 0
  atTag : tag d b c p q (delta d b g) ≠ 0
  atMate : mass d b p q (pairAt d (r-c*s) (kap d c p r) (delta d b g)) ≠ 0
  offMate : p-d*pairAt d (r-c*s) (kap d c p r) (delta d b g) ≠ 0

namespace Dir
variable (H : Dir d b c p q r g s)
include H

lemma setup (hl : l ≠ 0) : Setup d b c p q r g s l :=
  ⟨H.hc,H.gap,H.hd,H.hb,H.ng,hl,H.hp,H.chord⟩

lemma generic_end :
    ∀ᶠ t in cofinite, ∀ x, rootRel d (r-c*s) (kap d c p r) t x →
      End d b c p q r g s t⁻¹ x := by
  have hr : kap d c p r - (r-c*s)*d ≠ 0 := by
    rw [show kap d c p r - (r-c*s)*d = -c*(p-d*s) by unfold kap; ring]
    exact mul_ne_zero (neg_ne_zero.mpr H.hc) H.hp
  have h₁ := (succ_pencil H.hd).snd
  have h₂ := generic_ne (delta d b g)
  have h₃ := good_minors H.hd H.gap c r
  filter_upwards [generic_ne 0,generic_ends H.hk hr (h₁.and (h₂.and h₃))] with t ht hh x hx
  obtain ⟨ho,hn,hm⟩ := hh x hx
  refine ⟨H.setup (inv_ne_zero ht),?_,ho,sub_ne_zero.mpr hn,hm⟩
  unfold rootRel at hx
  unfold rootEq
  apply mul_left_cancel₀ ht
  rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ ht,one_mul]
  linear_combination hx

lemma chords (P : Response d b c p q r g) :
    ∀ᶠ t in cofinite, ∃ i j, Prime d b c p q r g s t⁻¹ i j ∧ tiltTest d b c p q r g i j ∧
      P.test i j := by
  filter_upwards [generic_roots d (r-c*s) H.hk,H.generic_end,
    tilt_generic H.move H.ng H.atPole H.hu H.atMate,
    P.generic H.move H.ng H.atTag (P.gx_ne H.pivot) H.offMate] with t hr he ht hw
  obtain ⟨i,j,hi,h₁,h₂⟩ := hr
  exact ⟨i,j,⟨⟨he i (root_of_sum h₁ h₂),he j (root_of_sum ((add_comm _ _).trans h₁)
    ((mul_comm _ _).trans h₂)),hi⟩,H.hk,H.hv⟩,ht _ _ hi h₁ h₂,hw _ _ hi h₁ h₂⟩

end Dir
end Secant


end
end G10
end QR3
end PU2
