module

public import PU2.QutritRank3G10BothSecantWitness
public import PU2.QutritRank3G10BothKernelsLift

@[expose] public section


/-!
# Three linear lifts and the reduced kernel equations

The parameters λ and μ specify the tested letter in the x,w,z
frame. The lifts are equations in the dual ground spaces. No choice
of a lift is asserted to be unique. The first coordinate of the
original kernel is recovered from the reduced data by (68).
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module
namespace Twin
namespace Kernel
variable {E : Axes z} {b c p q r s i j a d l m₀ : ℂ}

variable {μ : ℂ}

def ω (b p q l : ℂ) := b*l + σ b p q
def J (b p q l : ℂ) := (p-1)*ω b p q l - (1-b)*l
def F₀ (b p : ℂ) := 1-b*p
def letter (E : Axes z) (p l μ : ℂ) := l • E.x + smallW E p + μ • z

structure Choice (b p q l μ : ℂ) : Prop where
  mu : μ ≠ 0
  det : J b p q l ≠ 0

def scaleS (b c p q l μ : ℂ) :=
  (c*(ω b p q l+(1-b)*l)+μ*p*(1-b))/J b p q l
def alpha (b c p q l μ : ℂ) :=
  c*p*(c*l+(p-1)*μ)/J b p q l

lemma letter_pre (Z : A h n) :
    pre (letter E p l μ) Z =
      pre E.x ((l-p) • Z) + pre E.y Z + pre z ((μ-1) • Z) := by
  simp only [letter,smallW,pre_add,pre_sub,pre_scale,map_smul]
  module

lemma letter_y (E : Axes z) (p : ℂ) : letter E p p 1 = E.y := by
  unfold letter smallW
  module

lemma letter_W (E : Axes z) (p b : ℂ) : letter E p (p-1) (1-b) = W E b := by
  unfold letter smallW W
  module

lemma test_y (D : Chart h z E b c p q) : Choice b p q p 1 := by
  refine ⟨one_ne_zero,?_⟩
  rw [show J b p q p = K b p q by unfold J ω K σ; ring]
  exact D.K_ne

lemma test_W (D : Chart h z E b c p q) (hq : q ≠ 1) : Choice b p q (p-1) (1-b) := by
  refine ⟨sub_ne_zero.mpr D.tilt.symm,?_⟩
  rw [show J b p q (p-1) = (p-1)*(q-1) by unfold J ω σ; ring]
  exact mul_ne_zero (sub_ne_zero.mpr D.gap) (sub_ne_zero.mpr hq)

def firstRow (E : Axes z) (b p q : ℂ) (f H : A h n) :=
  -pre (W E b) f + pre (P₀ E b p q) H

def d₁ (p l : ℂ) (B L : A h n) := (p-1) • B - l • L
def d₂ (c p l μ : ℂ) (B L : A h n) := c • B + (c*l+μ*p) • L
def d₃ (b p q l : ℂ) (B L : A h n) := (1-b) • B - ω b p q l • L

structure First (E : Axes z) (b c p q l μ : ℂ) (Z : A h (n+1)) (U H : A h n) : Prop where
  output : Z = pre E.y H
  row : pre (W E b) U = l • pre E.y H + σ b p q • pre z H
  rest : ModZ z (c • pre E.x U + μ • pre E.y H)

structure Second (E : Axes z) (b c p q l μ : ℂ) (Z : A h (n+2)) (U B L R : A h n) : Prop where
  output : Z = pre E.y (pre E.y L)
  row : pre (W E b) U = pre E.y (d₁ p l B L) + σ b p q • pre z B
  other : pre (W E b) R = pre E.y (d₂ c p l μ B L) + (σ b p q*μ) • pre z L
  rest : ModZ z (c • pre E.x U + pre E.y (d₃ b p q l B L))

variable (D : Chart h z E b c p q)
include D

lemma first_step {Z : A h (n+1)} (he : pre (letter E p l μ) Z = 0) :
    ∃ U H, First E b c p q l μ Z U H := by
  rw [letter_pre] at he
  obtain ⟨U,H,S,h₁,h₂,h₃⟩ := lift D he
  rw [h₂,pre_P'] at h₁
  rw [h₂] at h₃
  refine ⟨U,H,h₂,?_,mod_iff.mpr ⟨S,?_⟩⟩
  · linear_combination (norm := module) -h₁
  linear_combination (norm := module) h₃

lemma second_step (J₀ : Choice b p q l μ) {Z : A h (n+2)} {U H : A h (n+1)}
    (H₀ : First E b c p q l μ Z U H) :
    ∃ V B L R, Second E b c p q l μ Z V B L R := by
  have hx : ModZ z (pre E.x (c • U) + pre E.y (μ • H)) := by
    rw [map_smul,map_smul]
    exact H₀.rest
  obtain ⟨R,T,hr,ht⟩ := mod_lift D hx
  let L := μ⁻¹ • T
  have he : T = μ • L := (smul_inv_smul₀ J₀.mu T).symm
  rw [he,map_smul] at ht hr
  have hL : H = pre E.y L := by
    apply sub_eq_zero.mp
    exact Mixed.cancel J₀.mu (by rw [smul_sub,ht,sub_self])
  have hw : pre E.x (-U) + pre E.y (U - l • H) +
      pre z (-b • U - σ b p q • H) = 0 := by
    have hh := H₀.row
    rw [pre_W] at hh
    simp only [map_neg,map_sub,map_smul]
    linear_combination (norm := module) hh
  obtain ⟨V,B,S,hv,hb,hs⟩ := lift D hw
  rw [pre_P'] at hv
  rw [pre_P'] at hr
  have hu : U = l • pre E.y L + pre E.y B := by
    rw [hL] at hb
    linear_combination (norm := module) hb
  rw [hu] at hv hr hs
  rw [hL] at hs
  refine ⟨V,B,L,R,H₀.output.trans (congrArg (pre E.y) hL),?_,?_,mod_iff.mpr ⟨S,?_⟩⟩
  · rw [d₁,map_sub,map_smul,map_smul]
    linear_combination (norm := module) -hv
  · rw [d₂,map_add,map_smul,map_smul]
    linear_combination (norm := module) -hr
  rw [d₃,ω,map_sub,map_smul,map_smul]
  linear_combination (norm := module) hs


lemma third_step {U T B : A h (n+1)} (he : pre (W E b) U = pre E.y T + σ b p q • pre z B) :
    ∃ f H : A h n,
      U = -pre (W E b) f + pre (P' E b p q) H ∧
      T = firstRow E b p q f H ∧
      ModZ z (pre (C₀ E b c) f + F₀ b p • pre E.y H - σ b p q • B) := by
  have hi : pre E.x (-U) + pre E.y (U-T) + pre z (-b • U - σ b p q • B) = 0 := by
    rw [pre_W] at he
    simp only [map_neg,map_sub,map_smul]
    linear_combination (norm := module) he
  obtain ⟨f,H,S,h₁,h₂,h₃⟩ := lift D hi
  have hu : U = -pre (W E b) f + pre (P' E b p q) H := by
    linear_combination (norm := module) -h₁
  refine ⟨f,H,hu,?_,mod_iff.mpr ⟨S + (b*b) • f + (b*σ b p q) • H,?_⟩⟩
  · rw [hu,split_P₀] at h₂
    rw [firstRow]
    linear_combination (norm := module) -h₂
  rw [hu,pre_W,pre_P'] at h₃
  rw [pre_C₀,F₀,map_add,map_add,map_smul,map_smul]
  linear_combination (norm := module) h₃

lemma collapse (hn : n ≤ 1) {U L : A h (n+1)} {f H : A h n}
    (hu : U = -pre (W E b) f + pre (P' E b p q) H)
    (he : ModZ z (c • pre E.x U + pre E.y L)) :
    L = -c • pre E.y H := by
  rw [← map_smul] at he
  obtain ⟨j,m,hj,hm⟩ := mod_lift D he
  have h₀ : pre (W E b) (-c • f - j) + pre (P' E b p q) (c • H+m) = 0 := by
    rw [hu] at hj
    rw [map_sub,map_smul,map_add,map_smul]
    linear_combination (norm := module) hj
  have ht := (independent D hn h₀).2
  rw [hm,eq_neg_of_add_eq_zero_right ht,map_neg,map_smul,neg_smul]




omit D in
structure Reduced (E : Axes z) (b c p q l μ : ℂ) (Z : A h (n+3)) (B L : A h (n+1))
    (f H U V : A h n) : Prop where
  output : Z = pre E.y (pre E.y L)
  one : d₁ p l B L = firstRow E b p q f H
  three : d₃ b p q l B L = -c • pre E.y H
  bmod : ModZ z (pre (C₀ E b c) f + F₀ b p • pre E.y H - σ b p q • B)
  lmod : ModZ z (pre (C₀ E b c) U + F₀ b p • pre E.y V -
    σ b p q • (μ • L - scaleS b c p q l μ • B))
  link : pre (W E b) U = pre (P₀ E b p q) V - alpha b c p q l μ • pre E.y H

omit D in
lemma scale_eq (J₀ : Choice b p q l μ) (c : ℂ) :
    J b p q l * scaleS b c p q l μ =
      c*(ω b p q l+(1-b)*l)+μ*p*(1-b) := mul_div_cancel₀ _ J₀.det

omit D in
lemma alpha_eq (J₀ : Choice b p q l μ) (c : ℂ) :
    J b p q l * alpha b c p q l μ =
      c*p*(c*l+(p-1)*μ) := mul_div_cancel₀ _ J₀.det

omit D in
lemma scaled (J₀ : Choice b p q l μ) {B L R H : A h n}
    (h₁ : d₁ p l B L = R) (h₃ : d₃ b p q l B L = -c • H) :
    d₂ c p l μ B L = scaleS b c p q l μ • R + alpha b c p q l μ • H := by
  apply sub_eq_zero.mp
  apply Mixed.cancel J₀.det
  rw [smul_sub,smul_add,smul_smul,smul_smul,scale_eq J₀,alpha_eq J₀]
  unfold d₁ at h₁
  unfold d₃ at h₃
  unfold d₂ J
  linear_combination (norm := module)
    (c*(ω b p q l+(1-b)*l)+μ*p*(1-b)) • h₁ - (c*l+(p-1)*(c*l+μ*p)) • h₃

lemma reduce (hn : n ≤ 1) (J₀ : Choice b p q l μ) {Z : A h (n+3)}
    {U B L R : A h (n+1)} (hs : Second E b c p q l μ Z U B L R) :
    ∃ f H V W, Reduced E b c p q l μ Z B L f H V W := by
  obtain ⟨f,H,h₁,h₂,h₃⟩ := third_step D hs.row
  have ho : pre (W E b) R = pre E.y (d₂ c p l μ B L) + σ b p q • pre z (μ • L) := by
    rw [map_smul,smul_smul]
    exact hs.other
  obtain ⟨g,k,_,h₄,h₅⟩ := third_step D ho
  have hh := collapse D hn h₁ hs.rest
  have ht := scaled J₀ h₂ hh
  let a := scaleS b c p q l μ
  refine ⟨f,H,g-a • f,k-a • H,hs.output,h₂,hh,h₃,?_,?_⟩
  · have he := h₅.sub (h₃.smul a)
    convert he using 1
    simp only [a,map_sub,map_smul]
    module
  rw [h₄,firstRow,firstRow] at ht
  simp only [map_sub,map_smul,a]
  linear_combination (norm := module) -ht

theorem reduction (hn : n ≤ 1) (J₀ : Choice b p q l μ) {Z : A h (n+3)}
    (he : pre (letter E p l μ) Z = 0) :
    ∃ B L f H U V, Reduced E b c p q l μ Z B L f H U V := by
  obtain ⟨_,_,ha⟩ := first_step D he
  obtain ⟨_,B,L,_,hb⟩ := second_step D J₀ ha
  exact ⟨B,L,reduce D hn J₀ hb⟩

end Kernel

namespace Kernel
variable {E : Axes z} {b c p q l μ : ℂ} {Z : A h (n+3)}
  {B L : A h (n+1)} {f H U V : A h n}

namespace Reduced
variable (R : Reduced E b c p q l μ Z B L f H U V)
include R

lemma scaleB :
    J b p q l • B = ω b p q l • firstRow E b p q f H + (c*l) • pre E.y H := by
  have ha := R.one
  have hb := R.three
  unfold d₁ at ha
  unfold d₃ at hb
  unfold J
  linear_combination (norm := module) ω b p q l • ha - l • hb

lemma scaleL :
    J b p q l • L = (1-b) • firstRow E b p q f H + (c*(p-1)) • pre E.y H := by
  have ha := R.one
  have hb := R.three
  unfold d₁ at ha
  unfold d₃ at hb
  unfold J
  linear_combination (norm := module) (1-b) • ha - (p-1) • hb

lemma zero (J₀ : Choice b p q l μ) (hf : f = 0) (hh : H = 0) : Z = 0 := by
  have hl := R.scaleL
  simp only [firstRow,hf,hh,map_zero,smul_zero,neg_zero,add_zero] at hl
  rw [R.output,Mixed.cancel J₀.det hl,map_zero,map_zero]

lemma output_eq (J₀ : Choice b p q l μ) {Z' : A h (n+3)}
    {B' L' : A h (n+1)} {g G U' V' : A h n}
    (S : Reduced E b c p q l μ Z' B' L' g G U' V') (hf : f = g) (hh : H = G) :
    Z = Z' := by
  subst g G
  have he : L = L' := by
    apply sub_eq_zero.mp
    exact Mixed.cancel J₀.det (by rw [smul_sub,R.scaleL,S.scaleL,sub_self])
  rw [R.output,S.output,he]

lemma scale (t : ℂ) : Reduced E b c p q l μ (t • Z) (t • B) (t • L)
    (t • f) (t • H) (t • U) (t • V) := by
  constructor
  · rw [R.output,map_smul,map_smul]
  · have he := congrArg (t • ·) R.one
    simp only [d₁,firstRow,map_smul] at he ⊢
    linear_combination (norm := module) he
  · have he := congrArg (t • ·) R.three
    simp only [d₃,map_smul] at he ⊢
    linear_combination (norm := module) he
  · convert R.bmod.smul t using 1
    simp only [map_smul]
    module
  · convert R.lmod.smul t using 1
    simp only [map_smul]
    module
  rw [map_smul,map_smul,map_smul,R.link]
  module

lemma plus {Z' : A h (n+3)} {B' L' : A h (n+1)} {g G U' V' : A h n}
    (S : Reduced E b c p q l μ Z' B' L' g G U' V') :
    Reduced E b c p q l μ (Z+Z') (B+B') (L+L') (f+g) (H+G) (U+U') (V+V') := by
  constructor
  · rw [R.output,S.output,map_add,map_add]
  · have ha := R.one
    have hb := S.one
    simp only [d₁,firstRow,map_add] at ha hb ⊢
    linear_combination (norm := module) ha + hb
  · have ha := R.three
    have hb := S.three
    simp only [d₃,map_add] at ha hb ⊢
    linear_combination (norm := module) ha + hb
  · convert R.bmod.add S.bmod using 1
    simp only [map_add]
    module
  · convert R.lmod.add S.lmod using 1
    simp only [map_add]
    module
  rw [map_add,map_add,map_add,R.link,S.link]
  module

end Reduced
end Kernel
end Twin


namespace Twin.Kernel
variable {b c p q l μ : ℂ}

lemma alpha_zero (J₀ : Choice b p q l μ) (hc : c ≠ 0) (hp : p ≠ 0)
    (ha : alpha b c p q l μ = 0) : c*l+(p-1)*μ = 0 := by
  have ht := alpha_eq J₀ c
  rw [ha,mul_zero] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left (mul_ne_zero hc hp)

lemma scale_zero (J₀ : Choice b p q l μ) (hc : c ≠ 0) (hp : p ≠ 0)
    (ha : alpha b c p q l μ = 0) : (p-1)*scaleS b c p q l μ = c := by
  have he := alpha_zero J₀ hc hp ha
  apply mul_left_cancel₀ J₀.det
  have ht := scale_eq J₀ c
  unfold J at ht ⊢
  linear_combination (p-1)*ht + (1-b)*p*he

lemma mu_zero (J₀ : Choice b p q l μ) (hc : c ≠ 0) (hp : p ≠ 0) (hd : p ≠ 1)
    (ha : alpha b c p q l μ = 0) : μ + l*scaleS b c p q l μ = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hd)
  linear_combination l*scale_zero J₀ hc hp ha + alpha_zero J₀ hc hp ha

end Twin.Kernel

namespace Twin.Kernel
variable {E : Axes z} {b c p q l μ : ℂ}

/-- In the zero-alpha case the two lifts determine the same class
after scaling. The scale is nonzero even if a numerator vanishes
in one of the other tests. -/
lemma scale_ne (J₀ : Choice b p q l μ) (D : Chart h z E b c p q)
    (ha : alpha b c p q l μ = 0) : scaleS b c p q l μ ≠ 0 := by
  intro he
  have hs := scale_zero J₀ D.nc D.np ha
  rw [he,mul_zero] at hs
  exact D.nc hs.symm

end Twin.Kernel

end
end G10
end QR3
end PU2
