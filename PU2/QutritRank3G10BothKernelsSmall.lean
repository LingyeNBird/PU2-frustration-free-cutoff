module

public import PU2.QutritRank3G10BothKernelsReduction
public import PU2.QutritRank3G10BothKernelsCount

@[expose] public section


/-!
# The first-letter quotient and the degree-three kernel

Eliminate B and L from the two congruences with the same
nonzero determinant. In the zero-alpha case a separate comparison
keeps the K coefficient. It serves in both degrees.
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

variable {μ : ℂ} {Z : A h (n+3)} {B L : A h (n+1)} {f H U V : A h n}

lemma base_eq (b p q l : ℂ) : base b p q l = J b p q l := rfl

lemma Choice.nonzero (J₀ : Choice b p q l μ) : base b p q l ≠ 0 := J₀.det

lemma pre_main (J₀ : Choice b p q l μ) (f H : A h n) :
    base b p q l • ((c-U₀ b p q l) • pre E.x f +
      U₀ b p q l • pre E.y f + T₀ b c p q l • pre E.y H) =
    J b p q l • (pre (C₀ E b c) f + F₀ b p • pre E.y H) -
      σ b p q • (ω b p q l • firstRow E b p q f H + (c*l) • pre E.y H) +
      pre z ((σ b p q*ω b p q l) • (b • f + σ b p q • H)) := by
  rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul,mul_sub,
    U₀_eq J₀.nonzero,T₀_eq J₀.nonzero,firstRow,pre_W,pre_P₀,pre_C₀]
  simp only [map_smul,map_add,uNum,tNum,F₀,base_eq,ω]
  module

namespace Reduced
variable (R : Reduced E b c p q l μ Z B L f H U V)
include R

lemma main_row (J₀ : Choice b p q l μ) :
    ModZ z ((c-U₀ b p q l) • pre E.x f +
      U₀ b p q l • pre E.y f + T₀ b c p q l • pre E.y H) := by
  apply ModZ.unscale _ J₀.nonzero
  rw [pre_main J₀,← R.scaleB]
  have he := R.bmod.smul (J b p q l)
  rw [smul_sub,smul_comm (J b p q l) (σ b p q)] at he
  exact he.add (mod_pre _ _)


lemma residual (J₀ : Choice b p q l μ) :
    ModZ z (pre (C₀ E b c) U + F₀ b p • pre E.y V -
      R₀ b p q l μ (scaleS b c p q l μ) • firstRow E b p q f H -
      J₁ b c p q l μ (scaleS b c p q l μ) • pre E.y H) := by
  apply ModZ.unscale _ J₀.nonzero
  rw [smul_sub,smul_sub,smul_smul,smul_smul,R₀_eq J₀.nonzero,J₁_eq J₀.nonzero]
  have he := R.lmod.smul (base b p q l)
  rw [smul_sub,smul_comm (base b p q l) (σ b p q),smul_sub,
    smul_comm (base b p q l) μ,smul_comm (base b p q l) (scaleS b c p q l μ),
    base_eq,R.scaleL,R.scaleB] at he
  convert he using 1
  unfold ω
  rw [base_eq]
  module

lemma zero_scale (D : Chart h z E b c p q) (J₀ : Choice b p q l μ)
    (ha : alpha b c p q l μ = 0) (hu : U = 0) (hv : V = 0) :
    ModZ z (firstRow E b p q f H - p • B) := by
  have ht := R.lmod
  rw [hu,hv,map_zero,map_zero,smul_zero,add_zero,zero_sub,← neg_smul] at ht
  have he := ht.unscale (neg_ne_zero.mpr D.sig)
  have hh := eq_neg_of_add_eq_zero_left (mu_zero J₀ D.nc D.np D.gap ha)
  have hm : μ • L - scaleS b c p q l μ • B =
      scaleS b c p q l μ • (firstRow E b p q f H - p • B) := by
    rw [← R.one,d₁]
    calc
      _ = -(l * scaleS b c p q l μ) • L - scaleS b c p q l μ • B :=
        congrArg (fun t : ℂ => t • L - scaleS b c p q l μ • B) hh
      _ = _ := by module
  rw [hm] at he
  exact he.unscale (scale_ne J₀ D ha)

lemma zero_row (D : Chart h z E b c p q) (J₀ : Choice b p q l μ)
    (ha : alpha b c p q l μ = 0) (hu : U = 0) (hv : V = 0) :
    ModZ z (pre E.x ((q-p*c) • f) + pre E.y (-q • f + K b p q • H)) := by
  have he := ((R.zero_scale D J₀ ha hu hv).smul (σ b p q)).sub (R.bmod.smul p)
  have ht := he.sub (mod_pre z (σ b p q • (b • f + σ b p q • H)))
  convert ht using 1
  rw [firstRow,pre_W,pre_P₀,pre_C₀]
  simp only [map_add,map_smul,σ,K,F₀]
  module

end Reduced

lemma clear_first (D : Chart h z E b c p q) {f : A h 0}
    (he : ModZ z ((c-s) • pre E.x f + s • pre E.y f)) : f = 0 := by
  rw [← map_smul,← map_smul] at he
  obtain ⟨ha,hb⟩ := mod_letters he
  apply Mixed.cancel D.nc
  linear_combination (norm := module) ha + hb

lemma clear_both (D : Chart h z E b c p q) {f H : A h 0}
    (he : ModZ z (pre E.x ((q-p*c) • f) + pre E.y (-q • f + K b p q • H))) :
    f = 0 ∧ H = 0 := by
  obtain ⟨ha,hb⟩ := mod_letters he
  have hf := Mixed.cancel (sub_ne_zero.mpr (sub_ne_zero.mp D.pc).symm) ha
  rw [hf,smul_zero,zero_add] at hb
  exact ⟨hf,Mixed.cancel D.K_ne hb⟩

lemma Reduced.clear (D : Chart h z E b c p q) (J₀ : Choice b p q l μ)
    {Z : A h 3} {B L : A h 1} {f H U V : A h 0}
    (R : Reduced E b c p q l μ Z B L f H U V) : Z = 0 := by
  obtain ⟨hu,hv,hh⟩ := basis_cancel D (F := U) (G := -V) (H := alpha b c p q l μ • H)
    (by rw [map_neg,map_smul,R.link]; module)
  rw [neg_eq_zero] at hv
  by_cases ha : alpha b c p q l μ = 0
  · obtain ⟨hf,hH⟩ := clear_both D (R.zero_row D J₀ ha hu hv)
    exact R.zero J₀ hf hH
  have hH := Mixed.cancel ha hh
  have he := R.main_row J₀
  rw [hH,map_zero,smul_zero,add_zero] at he
  exact R.zero J₀ (clear_first D he) hH

theorem injective_three (D : Chart h z E b c p q) (J₀ : Choice b p q l μ) :
    Function.Injective (pre (letter E p l μ) : A h 3 →ₗ[ℂ] A h 4) := by
  rw [injective_iff_map_eq_zero]
  intro Z he
  obtain ⟨_,_,_,_,_,_,R⟩ := reduction D (n := 0) (by decide) J₀ he
  exact R.clear D J₀

lemma Reduced.zero_case (D : Chart h z E b c p q) (J₀ : Choice b p q l μ)
    {Z : A h 4} {B L : A h 2} {f H U V : A h 1}
    (R : Reduced E b c p q l μ Z B L f H U V)
    (ha : alpha b c p q l μ = 0) (hu : U = 0) (hv : V = 0) (hf : f = 0) : H = 0 := by
  have he := R.zero_row D J₀ ha hu hv
  rw [hf,smul_zero,smul_zero,map_zero,zero_add,zero_add] at he
  exact Mixed.cancel D.K_ne (z_mod_y D (by decide) he)


/-! ## The second lift of the link in degree four -/

def raised (E : Axes z) (b p q : ℂ) (j t : A h n) :=
  -pre (W E b) j + pre (P' E b p q) t

lemma raised_eq (j t : A h n) :
    raised E b p q j t = firstRow E b p q j t + pre E.y t := by
  rw [raised,firstRow,split_P₀,add_assoc]

lemma x_W (D : Chart h z E b c p q) (t : A h n) :
    pre E.x (pre (W E b) t) = pre z (c • pre E.x t) := by
  apply LinearMap.ext
  intro Φ
  rw [apply_pre,apply_pre,apply_pre,LinearMap.smul_apply,apply_pre,(D.slots Φ).xw,map_smul]

lemma x_P (D : Chart h z E b c p q) (t : A h n) :
    pre E.x (pre (P' E b p q) t) = pre E.y (pre E.y t) - pre z (pre E.y t) := by
  rw [pre_P']
  apply LinearMap.ext
  intro Φ
  have he := congrArg t (D.slots Φ).wy
  simp only [map_sub,map_smul] at he
  simp only [LinearMap.sub_apply,apply_pre,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at he ⊢
  linear_combination -he

lemma x_raised (D : Chart h z E b c p q) (j t : A h n) :
    ModZ z (pre E.x (raised E b p q j t) - pre E.y (pre E.y t)) := by
  rw [raised,map_add,map_neg,x_W D,x_P D]
  exact mod_iff.mpr ⟨-c • pre E.x j - pre E.y t,by simp only [map_sub,map_smul]; module⟩

def linkMod (E : Axes z) (b c p q a : ℂ) (H : A h (n+1)) (j t : A h n) :=
  ModZ z ((σ b p q*a) • H - D₀ b c p q • pre (W E b) j -
    (p-1) • pre E.y (c • j + (1-q) • t))

structure Link (E : Axes z) (b c p q a : ℂ) (U V H : A h (n+1)) (j t : A h n) : Prop where
  one : U = raised E b p q j t
  two : (p-1) • V = firstRow E b p q j t + a • H
  congr : linkMod E b c p q a H j t

lemma link_result {j t : A h n} {H V : A h (n+1)}
    (hh : (p-1) • V - a • H = firstRow E b p q j t)
    (he : ModZ z (pre (C₀ E b c) j + F₀ b p • pre E.y t - σ b p q • V)) :
    linkMod E b c p q a H j t := by
  have ht := (he.smul (1-p)).add
    (mod_pre z ((-(p-1)*(c-b)*b) • j - (σ b p q)^2 • t))
  unfold linkMod
  convert ht using 1
  rw [firstRow,pre_W,pre_P₀] at hh
  rw [pre_W,pre_C₀]
  simp only [map_add,map_sub,map_smul,D₀,F₀,σ]
  unfold σ at hh
  linear_combination (norm := module) -(q-b*p) • hh

lemma Reduced.link_lift (D : Chart h z E b c p q)
    {Z : A h (n+4)} {B L : A h (n+2)} {f H U V : A h (n+1)}
    (R : Reduced E b c p q l μ Z B L f H U V) :
    ∃ j t, Link E b c p q (alpha b c p q l μ) U V H j t := by
  have he := R.link
  rw [pre_P₀] at he
  obtain ⟨j,t,h₁,h₂,h₃⟩ := third_step D (U := U)
    (T := (p-1) • V - alpha b c p q l μ • H) (B := V)
    (by rw [he,map_sub,map_smul,map_smul]; module)
  exact ⟨j,t,h₁,sub_eq_iff_eq_add.mp h₂,link_result h₂ h₃⟩


lemma Link.substitute (D : Chart h z E b c p q)
    {j t : A h n} {H U V : A h (n+1)} (I : Link E b c p q a U V H j t) :
    ModZ z ((p-1) • (pre (C₀ E b c) U + F₀ b p • pre E.y V) -
      pre E.y ((1-b) • firstRow E b p q j t + (c*(p-1)) • pre E.y t +
        (F₀ b p*a) • H)) := by
  have he := (x_raised D j t).smul ((p-1)*(c-b))
  have hv := congrArg (pre E.y) I.two
  rw [map_smul,map_add,map_smul] at hv
  convert he using 1
  rw [pre_C₀,I.one]
  simp only [raised_eq,map_add,map_smul,F₀]
  linear_combination (norm := module) (1-b*p) • hv

def secondMod (E : Axes z) (b c p q r s : ℂ) (f H : A h (n+1)) (j t : A h n) :=
  ModZ z (r • pre (W E b) f + pre E.y
    (((1-b)/(p-1)) • firstRow E b p q j t + c • pre E.y t - s • H))

lemma finish_second (D : Chart h z E b c p q)
    {j t : A h n} {f H U V : A h (n+1)}
    (I : Link E b c p q a U V H j t)
    (he : ModZ z (pre (C₀ E b c) U + F₀ b p • pre E.y V -
      R₀ b p q l μ s • firstRow E b p q f H -
      J₁ b c p q l μ s • pre E.y H)) :
    secondMod E b c p q (R₀ b p q l μ s) (T₁ b c p q l μ s a) f H j t := by
  let r := R₀ b p q l μ s
  have ht := ((he.smul (p-1)).sub (I.substitute D)).add
    (mod_pre z (((p-1)*r*σ b p q) • H))
  unfold secondMod
  apply ModZ.unscale _ (sub_ne_zero.mpr D.gap)
  rw [map_sub,map_add,map_smul,map_smul,map_smul,
    smul_add,smul_sub,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
    T₁_eq D.gap,mul_div_cancel₀ _ (sub_ne_zero.mpr D.gap)]
  convert ht using 1
  simp only [firstRow,pre_P₀,map_smul,map_add,F₀,r]
  module

abbrev rTest (b c p q l μ : ℂ) := R₀ b p q l μ (scaleS b c p q l μ)
abbrev sTest (b c p q l μ : ℂ) := T₁ b c p q l μ (scaleS b c p q l μ) (alpha b c p q l μ)

lemma Reduced.second_row (D : Chart h z E b c p q) (J₀ : Choice b p q l μ)
    {Z : A h (n+4)} {B L : A h (n+2)} {f H U V : A h (n+1)} {j t : A h n}
    (R : Reduced E b c p q l μ Z B L f H U V)
    (I : Link E b c p q (alpha b c p q l μ) U V H j t) :
    secondMod E b c p q (rTest b c p q l μ) (sTest b c p q l μ) f H j t :=
  finish_second D I (R.residual J₀)

/-- Modulo z the two remaining relations are xW = 0 and xP' = yy.
Their converse in degree two just uses the lift. -/
lemma raise_of_mod (D : Chart h z E b c p q) {f G : A h 1} (ha : a ≠ 0)
    (he : ModZ z (a • pre E.x f + pre E.y G)) :
    ∃ j t, f = raised E b p q j t := by
  rw [← map_smul] at he
  obtain ⟨j,t,hj,_⟩ := mod_lift D he
  refine ⟨(-a⁻¹) • j,(-a⁻¹) • t,?_⟩
  rw [raised,map_smul,map_smul,neg_smul,neg_smul,neg_neg,← sub_eq_add_neg,← smul_sub,← hj,
    inv_smul_smul₀ ha]

lemma raise_main (D : Chart h z E b c p q) {f H : A h 1} (ha : c-r ≠ 0)
    (he : ModZ z ((c-r) • pre E.x f + r • pre E.y f + s • pre E.y H)) :
    ∃ j t, f = raised E b p q j t := by
  rw [add_assoc,← map_smul,← map_smul,← map_smul,← map_add,map_smul] at he
  exact raise_of_mod D ha he

lemma raise_second (D : Chart h z E b c p q) {f H : A h 1} {j t : A h 0} (hr : r ≠ 0)
    (he : secondMod E b c p q r s f H j t) : ∃ i k, f = raised E b p q i k := by
  apply raise_of_mod D (f := f) (neg_ne_zero.mpr hr)
    (G := r • f + (((1-b)/(p-1)) • firstRow E b p q j t + c • pre E.y t - s • H))
  unfold secondMod at he
  have ht := he.add (mod_pre z ((r*b) • f))
  convert ht using 1
  rw [pre_W,map_add,map_smul,map_smul]
  module

lemma main_raised (D : Chart h z E b c p q) {H : A h 1} {j t : A h 0}
    (he : ModZ z ((c-r) • pre E.x (raised E b p q j t) +
      r • pre E.y (raised E b p q j t) + s • pre E.y H)) :
    s • H = -r • firstRow E b p q j t - c • pre E.y t := by
  apply sub_eq_zero.mp
  apply z_mod_y D (by decide)
  have ht := he.sub ((x_raised D j t).smul (c-r))
  convert ht using 1
  simp only [map_sub,map_smul,raised_eq,map_add]
  module

lemma second_raised (D : Chart h z E b c p q) {H : A h 1} {j t i k : A h 0}
    (he : secondMod E b c p q r s (raised E b p q i k) H j t) :
    s • H = r • firstRow E b p q i k +
      ((1-b)/(p-1)) • firstRow E b p q j t + c • pre E.y t := by
  apply sub_eq_zero.mp
  apply z_mod_y D (by decide)
  unfold secondMod at he
  have ht := ((he.add ((x_raised D i k).smul r)).add
    (mod_pre z ((r*b) • raised E b p q i k))).smul (-1)
  convert ht using 1
  rw [pre_W]
  simp only [map_sub,map_add,map_smul,raised_eq]
  module

lemma second_simple (D : Chart h z E b c p q) {f H : A h 1} {j t : A h 0}
    (he : secondMod E b c p q 0 s f H j t) :
    s • H = ((1-b)/(p-1)) • firstRow E b p q j t + c • pre E.y t := by
  unfold secondMod at he
  simp only [zero_smul,zero_add] at he
  exact (sub_eq_zero.mp (z_mod_y D (by decide) he)).symm

lemma main_simple (D : Chart h z E b c p q) {f H : A h 1}
    (he : ModZ z ((c-c) • pre E.x f + c • pre E.y f + s • pre E.y H)) :
    c • f = -s • H := by
  rw [sub_self,zero_smul,zero_add,← map_smul,← map_smul,← map_add] at he
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left (z_mod_y D (by decide) he)

end Kernel
end Twin

namespace Twin.Kernel
variable {E : Axes z} {b c p q a : ℂ}

lemma Link.combo {U V H U' V' H' : A h (n+1)} {j t j' t' : A h n}
    (I : Link E b c p q a U V H j t) (I' : Link E b c p q a U' V' H' j' t')
    (x y : ℂ) : Link E b c p q a (x • U + y • U') (x • V + y • V') (x • H + y • H')
      (x • j + y • j') (x • t + y • t') := by
  constructor
  · rw [I.one,I'.one]
    simp only [raised,map_add,map_smul]
    module
  · have hi := I.two
    have hi' := I'.two
    simp only [firstRow,map_add,map_smul] at hi hi' ⊢
    linear_combination (norm := module) x • hi + y • hi'
  unfold linkMod
  have hi := I.congr
  have hi' := I'.congr
  unfold linkMod at hi hi'
  convert (hi.smul x).add (hi'.smul y) using 1
  simp only [map_add,map_smul]
  module

end Twin.Kernel

end
end G10
end QR3
end PU2
