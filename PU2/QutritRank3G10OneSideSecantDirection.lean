module

public import PU2.QutritRank3G10OneSideSecantRoots

@[expose] public section


/-!
# Simultaneous selection of chord direction and pole

Both the binary intersection and the mate of the special endpoint
are nonconstant projective coordinates. Pullback of cofinite sets
under these two maps handles all fixed exceptional points.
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

def anchor (d b p q g : ℂ) := (p+q*g)/(d+b*g)
def mateTop (d b c p r g : ℂ) := kap d c p r * (b-1) * (d+b*g)
def mateDen (d b c p q r g : ℂ) := (r*b-c*q)*delta d b g - kap d c p r

namespace Coeff
variable (H : Coeff d b c p q r)
include H

lemma source_pencil : Pencil (fun g => p+q*g) (fun g => d+b*g) := by
  refine ⟨q,p,b,d,?_,fun _ => by ring,fun _ => by ring⟩
  rw [show q*d-p*b = -det d b p q by unfold det; ring]
  exact neg_ne_zero.mpr H.hd

lemma pole_pencil : Pencil (delta d b) (fun _ => 1) := by
  refine ⟨b-1,d,0,1,?_,fun _ => by unfold delta; ring,fun _ => by ring⟩
  simpa using sub_ne_zero.mpr H.hb

lemma polar {P : ℂ → Prop} (ha : ∀ᶠ t in cofinite, P t) :
    ∀ᶠ g in cofinite, P (delta d b g) := by
  simpa only [div_one] using H.pole_pencil.lift ha

lemma mate_pencil : Pencil (mateTop d b c p r) (mateDen d b c p q r) := by
  refine ⟨kap d c p r*(b-1)*b,kap d c p r*(b-1)*d,(r*b-c*q)*(b-1),
    (r*b-c*q)*d-kap d c p r,?_,fun _ => by unfold mateTop; ring,
    fun _ => by unfold mateDen delta; ring⟩
  have ht := mul_ne_zero (mul_ne_zero H.hk (sub_ne_zero.mpr H.hb)) (mul_ne_zero H.hc H.hd)
  unfold kap det at ht
  unfold kap
  intro he
  apply ht
  linear_combination he

lemma lead_pencil : Pencil (leadV d b c p r) (leadU d b c p q r) := by
  refine ⟨c*(b-1)*p,(c*d-r)*p+kap d c p r*d,c*(b-1)*q,(c*d-r)*q+kap d c p r*b,
    ?_,fun _ => by unfold leadV delta; ring,fun _ => by unfold leadU delta; ring⟩
  have ht := mul_ne_zero (mul_ne_zero H.hc (sub_ne_zero.mpr H.hb)) (mul_ne_zero H.hk H.hd)
  unfold det at ht
  intro he
  apply ht
  linear_combination he

lemma generic_pivot :
    ∀ᶠ g in cofinite, pivotG d b c p r (leadV d b c p r g) (leadU d b c p q r g) ≠ 0 := by
  filter_upwards [H.lead_pencil.quad ((b-1)*c) (r-d*c-(b-1)*d) (d*d-p)
    (mul_ne_zero (sub_ne_zero.mpr H.hb) H.hc)] with g hg
  intro he
  unfold pivotG at he
  apply hg
  linear_combination he

lemma generic_mass : ∀ᶠ i in cofinite, mass d b p q i ≠ 0 := by
  have hk : q-d*b ≠ 0 ∨ -((b-1)*b) ≠ 0 := by
    by_contra! hh
    have hb := (mul_eq_zero.mp (neg_eq_zero.mp hh.2)).resolve_left (sub_ne_zero.mpr H.hb)
    apply H.hd
    rw [det,sub_eq_zero.mp hh.1,hb]
    ring
  simpa only [mass,neg_mul,sub_eq_add_neg] using (succ_pencil H.hd).lin hk

lemma generic_tag : ∀ᶠ i in cofinite, tag d b c p q i ≠ 0 :=
  (succ_pencil H.hd).lin (.inl (sub_ne_zero.mpr H.gap.symm))


omit H in
lemma mate (hg : g ≠ 0) (hd : d+b*g ≠ 0) (he : mateDen d b c p q r g ≠ 0) :
    (r-c*anchor d b p q g)*delta d b g - kap d c p r ≠ 0 ∧
    pairAt d (r-c*anchor d b p q g) (kap d c p r) (delta d b g) =
      mateTop d b c p r g / mateDen d b c p q r g := by
  have ha : anchor d b p q g * (d+b*g) = p+q*g := div_mul_cancel₀ _ hd
  have hh : ((r-c*anchor d b p q g)*delta d b g - kap d c p r) * (d+b*g) =
      g * mateDen d b c p q r g := by
    unfold mateDen delta kap
    linear_combination -c * (d+(b-1)*g) * ha
  have hn := left_ne_zero_of_mul (hh.symm ▸ mul_ne_zero hg he :
    ((r-c*anchor d b p q g)*delta d b g - kap d c p r) * (d+b*g) ≠ 0)
  refine ⟨hn,?_⟩
  rw [pairAt,div_eq_div_iff hn he,mateTop]
  rw [delta] at hh ⊢
  linear_combination -kap d c p r * (b-1) * hh

lemma directions : ∀ᶠ g in cofinite, Dir d b c p q r g (anchor d b p q g) := by
  have hs := succ_pencil H.hd
  have hm := H.mate_pencil
  filter_upwards [generic_ne 0,H.source_pencil.snd,H.source_pencil.lift hs.snd,
    H.lead_pencil.fst,H.lead_pencil.snd,H.generic_pivot,H.polar hs.fst,H.polar H.generic_tag,
    hm.snd,hm.lift H.generic_mass,hm.lift hs.snd] with g hg hd hp hv hu h₀ ht he hn hw hx
  obtain ⟨hr,hj⟩ := mate hg hd hn
  refine ⟨H,hg,hp,?_,hv,hu,h₀,hr,ht,he,by rw [hj]; exact hw,by rw [hj]; exact hx⟩
  have ha : anchor d b p q g * (d+b*g) = p+q*g := div_mul_cancel₀ _ hd
  linear_combination -ha

end Coeff
end Secant

end
end G10
end QR3
end PU2
