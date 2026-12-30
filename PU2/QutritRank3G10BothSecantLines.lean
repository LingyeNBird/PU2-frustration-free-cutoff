module

public import PU2.QutritRank3G10OffBinaryRanks
public import PU2.QutritRank3G10BothSecantProjective
public import PU2.QutritRank3G10BothSecantReverse

@[expose] public section


/-!
# Clearing both denominators of the two scalar tests

Keep i = 0 as an ordinary endpoint even if its successor has first
coordinate zero. Multiplication by the chord scale also allows the
pole of the shifted row to coincide with that endpoint. All linear
combinations work on homogeneous suffixes of arbitrary degree.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module QSkew
namespace Twin
open Secant Homogeneous
variable {F : Type} [Ring F] [Algebra ℂ F] {X Y Z U V T L R S : F}
variable {a b c p q g i j l s : ℂ}

def t₀ (b q i : ℂ) := b*i-q
def k₀ (p i : ℂ) := p-i
def A₀ (b c p q s i : ℂ) := -(p-s)*c*t₀ b q i - (b-1)*den b p q s i
def B₀ (b c p q s i : ℂ) := (p-1)*den b p q s i + (p-s)*c*k₀ p i
def D₀ (b p q i : ℂ) := (p-1)*t₀ b q i - (b-1)*k₀ p i
def M₀ (b p q i : ℂ) := (q-b)*t₀ b q i - b*(b-1)*k₀ p i
def N₀ (b c p q i : ℂ) := (σ b p q+p-1)*t₀ b q i + (σ b p q*c-(b-1))*k₀ p i
def Z₀ (b c p q i : ℂ) := (c-b)*D₀ b p q i - σ b p q*t₀ b q i

structure Line (TX TY TW F₁ H RY : F) (b c p q s i : ℂ) : Prop where
  fst : den b p q s i • (c • D₀ b p q i • TX + M₀ b p q i • TW) =
    (k₀ p i * A₀ b c p q s i) • F₁
  snd : den b p q s i • (N₀ b c p q i • TY + (p*Z₀ b c p q i) • TX) +
    k₀ p i • (c • B₀ b c p q s i • RY + A₀ b c p q s i • H) = 0

def ScalarRows (X Y Z U V T L R S : F) (b c p q : ℂ) : Prop :=
  Rows X Y Z U V T L R S 1 b c p q (p*c)

def HRow (X Y Z R : F) (p q : ℂ) := R * Secant.lam X Z p q - R*Y

lemma left_coordinates (H : ScalarRows X Y Z U V T L R S b c p q) :
    R*Secant.W X Y Z 1 b = (p*c-q) • (U*X) + q • (U*Y) ∧
    HRow X Y Z R p q = -p • (R*Secant.W X Y Z 1 b) + K b p q • (U*Y) := by
  have hh := Rows.left_w H
  have hw := hh.1
  have hu := Rows.uz H
  have hy := Rows.vy H
  rw [Rows.S_eq H,sub_mul,add_mul,smul_mul_assoc,smul_mul_assoc] at hy
  have hf : R*Secant.W X Y Z 1 b = (p*c-q) • (U*X) + q • (U*Y) := by
    rw [hw,Secant.W,mul_sub,mul_sub,mul_smul_comm,mul_smul_comm,hu]
    module
  refine ⟨hf,?_⟩
  have hl : U*Secant.lam X Z p q = p • (U*X) := by
    rw [Secant.lam,mul_add,mul_smul_comm,mul_smul_comm,hu,smul_zero,add_zero]
  rw [hf,HRow,Rows.R_eq H,add_mul,smul_mul_assoc,smul_mul_assoc,add_mul,smul_mul_assoc,
    smul_mul_assoc,hl,K]
  linear_combination (norm := module) -p • hy


namespace ScalarRows
variable (H : ScalarRows X Y Z U V T L R S b c p q)
include H

lemma pi_lam :
    piRow R L T 1 b * Secant.lam X Z p q =
      HRow X Y Z R p q + T*Y + (p*(c-b)) • (T*X) := by
  have hh := Rows.ly H
  have hl : T*Secant.lam X Z p q = p • (T*X) := by
    rw [Secant.lam,mul_add,mul_smul_comm,mul_smul_comm,Rows.tz H,smul_zero,add_zero]
  rw [piRow,sub_mul,sub_mul,smul_mul_assoc,smul_mul_assoc,hl,HRow]
  rw [sub_mul] at hh
  linear_combination (norm := module) hh

lemma first (H₁ : TestsAt X Y Z T L R (b*s-q) b c p q (p-s) i) :
    den b p q s i • (c • D₀ b p q i • (T*X) + M₀ b p q i • (T*Secant.W X Y Z 1 b)) =
      (k₀ p i * A₀ b c p q s i) • (R*Secant.W X Y Z 1 b) := by
  have hh := TestPair.first H₁
  rw [l₀_eq] at hh
  simp only [shifted,piRow,gamRow,smul_mul_assoc,add_mul,sub_mul,Rows.lw H] at hh
  unfold D₀ M₀ A₀ den k₀ t₀
  linear_combination (norm := module) hh

lemma second (H₁ : TestsAt X Y Z T L R (b*s-q) b c p q (p-s) i) :
    den b p q s i • (N₀ b c p q i • (T*Y) + (p*Z₀ b c p q i) • (T*X)) +
    k₀ p i • (c • B₀ b c p q s i • (R*Y) + A₀ b c p q s i • HRow X Y Z R p q) = 0 := by
  have hh := TestPair.second H₁
  rw [l₀_eq,l₁,l₂] at hh
  have hl : T*Secant.lam X Z p q = p • (T*X) := by
    rw [Secant.lam,mul_add,mul_smul_comm,mul_smul_comm,Rows.tz H,smul_zero,add_zero]
  have hm := Rows.ly H
  rw [sub_mul] at hm
  simp only [shifted,piRow,gamRow,smul_mul_assoc,add_mul,sub_mul,hl] at hh
  unfold N₀ Z₀ D₀ A₀ B₀ k₀ t₀ HRow σ
  unfold den
  linear_combination (norm := module) hh -
    (scale (b*s-q) b (p-s) i * ((p-1)*(b*i-q)-(b-1)*(p-i))) • hm

end ScalarRows

lemma line_test (H : ScalarRows X Y Z U V T L R S b c p q)
    (H₁ : TestsAt X Y Z T L R (b*s-q) b c p q (p-s) i) :
    Line (T*X) (T*Y) (T*Secant.W X Y Z 1 b) (R*Secant.W X Y Z 1 b)
      (HRow X Y Z R p q) (R*Y) b c p q s i := ⟨H.first H₁,H.second H₁⟩


def hinge (b c p q s : ℂ) :=
  (p-1)*(q-1)*(b*s-q)-(p-s)*((b-1)*(b*p-1)+c*σ b p q)

lemma at_zero (b c p q : ℂ) : hinge b c p q 0 = -edgeCost b c p q := by
  unfold hinge edgeCost
  ring

lemma matrix_first (b p q i : ℂ) :
    D₀ b p q i * M₀ b p q 0 - M₀ b p q i * D₀ b p q 0 =
      -i*(b-1)*(σ b p q)^2 := by
  unfold D₀ M₀ k₀ t₀ σ
  ring

lemma matrix_second (b c p q s i : ℂ) :
    A₀ b c p q s i * B₀ b c p q s 0 - B₀ b c p q s i * A₀ b c p q s 0 =
      -(p-s)*c*i*hinge b c p q s := by
  unfold A₀ B₀ k₀ t₀ den scale hinge σ
  ring

lemma k_first (b c p q i : ℂ) : c*D₀ b p q i-M₀ b p q i = Z₀ b c p q i := by
  unfold Z₀ D₀ M₀ σ
  ring

structure Independent (b c p q s i : ℂ) : Prop where
  sig : σ b p q ≠ 0
  nc : c ≠ 0
  tilt : b ≠ 1
  np : p ≠ 0
  ni : i ≠ 0
  off : p-i ≠ 0
  nz : p-s ≠ 0
  nd : den b p q s i ≠ 0
  endTest : den b p q s 0 ≠ 0
  reg : hinge b c p q s ≠ 0

namespace Line
variable {U₁ U₂ V₁ V₂ H₀ F₀ G₀ : F}
variable (h₁ : Line U₁ U₂ (U₂-U₁) F₀ H₀ G₀ b c p q s i)
variable (h₂ : Line U₁ U₂ (U₂-U₁) F₀ H₀ G₀ b c p q s 0)
include h₁

lemma t_eq (hf : F₀ = 0) (hn : den b p q s i ≠ 0) :
    Z₀ b c p q i • U₁ + M₀ b p q i • U₂ = 0 := by
  have hh := h₁.fst
  rw [hf,smul_zero] at hh
  rw [← k_first]
  have ht := Graded.Cubic.cancel_scale hn hh
  linear_combination (norm := module) ht

lemma u_eq (ht : U₁ = 0) (hy : U₂ = 0) (hn : p-i ≠ 0) :
    A₀ b c p q s i • H₀ + B₀ b c p q s i • (c • G₀) = 0 := by
  have hh := h₁.snd
  simp only [ht,hy,smul_zero,add_zero,zero_add] at hh
  have he := Graded.Cubic.cancel_scale (show k₀ p i ≠ 0 from hn) hh
  linear_combination (norm := module) he

lemma isolated (hf : F₀ = 0) (hh : H₀ = 0) (hg : G₀ = 0) (hn : den b p q s i ≠ 0)
    (hz : Z₀ b c p q i ≠ 0) (he : N₀ b c p q i - p*M₀ b p q i ≠ 0) :
    U₁ = 0 ∧ U₂ = 0 := by
  have ht := h₁.snd
  simp only [hh,hg,smul_zero,add_zero] at ht
  have hs := Graded.Cubic.cancel_scale hn ht
  have h₀ := h₁.t_eq hf hn
  have hy : U₂ = 0 := by
    apply Graded.Cubic.cancel_scale he
    linear_combination (norm := module) hs - p • h₀
  rw [hy,smul_zero,add_zero] at h₀
  exact ⟨Graded.Cubic.cancel_scale hz h₀,hy⟩


include h₂
lemma separate (J : Independent b c p q s i) (hf : F₀ = 0) :
    U₁ = 0 ∧ U₂ = 0 ∧ H₀ = 0 ∧ G₀ = 0 := by
  have he : Z₀ b c p q i * M₀ b p q 0 - M₀ b p q i * Z₀ b c p q 0 ≠ 0 := by
    rw [← k_first,← k_first,show (c*D₀ b p q i-M₀ b p q i)*M₀ b p q 0 -
          M₀ b p q i*(c*D₀ b p q 0-M₀ b p q 0) =
          c*(D₀ b p q i*M₀ b p q 0 - M₀ b p q i*D₀ b p q 0) by ring,matrix_first]
    exact mul_ne_zero J.nc (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr J.ni)
      (sub_ne_zero.mpr J.tilt)) (pow_ne_zero _ J.sig))
  obtain ⟨hx,hy⟩ := Mixed.linear_eliminate he (h₁.t_eq hf J.nd) (h₂.t_eq hf J.endTest)
  have ht : A₀ b c p q s i * B₀ b c p q s 0 - B₀ b c p q s i * A₀ b c p q s 0 ≠ 0 := by
    rw [matrix_second]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr J.nz) J.nc) J.ni) J.reg
  obtain ⟨hm,hg⟩ := Mixed.linear_eliminate ht (h₁.u_eq hx hy J.off)
    (h₂.u_eq hx hy (by simpa using J.np))
  exact ⟨hx,hy,hm,Mixed.cancel J.nc hg⟩

omit h₁ h₂ in
lemma at_pole {TX TY TW F₁ H RY : F}
    (hh : Line TX TY TW F₁ H RY b c p q 0 0)
    (hp : p ≠ 0) (hc : c ≠ 0) (hq : q ≠ 0) (he : den b p q 0 0 = 0) :
    F₁ = 0 ∧ c • p • RY + q • H = 0 := by
  have ht := hh.fst
  have hv := hh.snd
  simp only [A₀,B₀,t₀,k₀,he,zero_smul,mul_zero,sub_zero,zero_sub,neg_mul,mul_neg,
    neg_neg,zero_add] at ht hv
  refine ⟨Graded.Cubic.cancel_scale (mul_ne_zero hp (mul_ne_zero (mul_ne_zero hp hc) hq))
    ht.symm,?_⟩
  apply Graded.Cubic.cancel_scale (mul_ne_zero hp (mul_ne_zero hp hc))
  linear_combination (norm := module) hv

end Line

structure Pole (b c p q i : ℂ) : Prop where
  hp : p ≠ 0
  hc : c ≠ 0
  hq : q ≠ 0
  pole : den b p q 0 0 = 0
  nd : den b p q 0 i ≠ 0
  nz : Z₀ b c p q i ≠ 0
  rank : N₀ b c p q i-p*M₀ b p q i ≠ 0

lemma line_pair {TX TY F₁ H RY : F} (J : Pole b c p q i)
    (h₁ : Line TX TY (TY-TX) F₁ H RY b c p q 0 i)
    (h₂ : Line TX TY (TY-TX) F₁ H RY b c p q 0 0) (hy : RY = 0) :
    TX = 0 ∧ TY = 0 ∧ F₁ = 0 ∧ H = 0 := by
  obtain ⟨hf,hh⟩ := Line.at_pole h₂ J.hp J.hc J.hq J.pole
  rw [hy,smul_zero,smul_zero,zero_add] at hh
  obtain ⟨hx,ht⟩ := h₁.isolated hf (Mixed.cancel J.hq hh) hy J.nd J.nz J.rank
  exact ⟨hx,ht,hf,Mixed.cancel J.hq hh⟩

namespace ScalarRows
variable (H : ScalarRows X Y Z U V T L R S b c p q)
include H

lemma at_t : T * Secant.W X Y Z 1 b = T*Y - T*X := by
  rw [Secant.W,mul_sub,mul_sub,mul_smul_comm,mul_smul_comm,Rows.tz H,one_smul,smul_zero,sub_zero]

lemma line (h₁ : TestsAt X Y Z T L R (b*s-q) b c p q (p-s) i) :
    Line (T*X) (T*Y) (T*Y-T*X) (R*Secant.W X Y Z 1 b) (HRow X Y Z R p q) (R*Y)
      b c p q s i := by
  rw [← H.at_t]
  exact line_test H h₁

lemma input (hpc : p*c-q ≠ 0) (hk : K b p q ≠ 0) (hf : R*Secant.W X Y Z 1 b = 0)
    (hh : HRow X Y Z R p q = 0) : U*X = 0 ∧ U*Y = 0 := by
  obtain ⟨ha,hb⟩ := left_coordinates H
  rw [hh,hf,smul_zero,zero_add] at hb
  have hy := Graded.Cubic.cancel_scale hk hb.symm
  rw [hf,hy,smul_zero,add_zero] at ha
  exact ⟨Graded.Cubic.cancel_scale hpc ha.symm,hy⟩

lemma remaining (hp : p ≠ 0) (hu : U = 0) (ht : T = 0) (hy : R*Y = 0) :
    V*Secant.W X Y Z 1 b = 0 ∧ V*Secant.lam X Z p q = 0 ∧ V*Y = 0 ∧
    L*Secant.W X Y Z 1 b = 0 ∧ L*Secant.lam X Z p q = 0 := by
  rw [Rows.R_eq H,hu,smul_zero,add_zero,smul_mul_assoc] at hy
  have hh := Graded.Cubic.cancel_scale hp hy
  obtain ⟨hv,hl,h₁,h₂⟩ := Rows.components H hu ht
  rw [hh,smul_zero] at h₁ h₂
  exact ⟨hv,h₁,hh,hl,h₂⟩

end ScalarRows

namespace Chart
variable {E : Axes z} (D : Chart h z E b c p q)
include D

lemma ordinary (hs : p-s ≠ 0) (hz : den b p q s 0 ≠ 0) (he : hinge b c p q s ≠ 0)
    (hi : i ≠ 0) (hp : p-i ≠ 0) (hn : den b p q s i ≠ 0) : Independent b c p q s i :=
  ⟨D.sig,D.nc,D.tilt,D.np,hi,hp,hs,hn,hz,he⟩

lemma zero_q (he : den b p q 0 0 = 0) : q ≠ 0 := by
  intro hq
  rw [den_zero,sub_zero,σ,hq] at he
  apply mul_ne_zero (sub_ne_zero.mpr D.tilt) D.np
  linear_combination -he

lemma generic_pole (he : den b p q 0 0 = 0) :
    ∀ᶠ i in Filter.cofinite, Pole b c p q i := by
  have hd : Secant.det 1 b p q ≠ 0 := by
    rw [Secant.det,one_mul]
    exact sub_ne_zero.mpr (sub_ne_zero.mp D.sig).symm
  have ht : (c-b)*(p-1)-σ b p q ≠ 0 ∨ -((c-b)*(b-1)) ≠ 0 := by
    by_contra! hh
    have hh' := (mul_eq_zero.mp (neg_eq_zero.mp hh.2)).resolve_right (sub_ne_zero.mpr D.tilt)
    have hh₁ := hh.1
    rw [hh',zero_mul,zero_sub,neg_eq_zero] at hh₁
    exact D.sig hh₁
  have hu : σ b p q+p-1-p*(q-b) ≠ 0 ∨ σ b p q*c-(b-1)+p*b*(b-1) ≠ 0 := by
    by_contra! hh
    have hq : q = 1 := by
      apply sub_eq_zero.mp
      apply mul_left_cancel₀ (sub_ne_zero.mpr D.gap)
      unfold σ at hh
      linear_combination -hh.1
    apply D.no_cycle hq
    apply mul_left_cancel₀ D.sig
    unfold σ at hh ⊢
    linear_combination hh.2 + (1-b)*hq
  filter_upwards [Homogeneous.nondegenerate D 0,(succ_pencil hd).lin ht,
    (succ_pencil hd).lin hu] with i hn hx hy
  refine ⟨D.np,D.nc,D.zero_q he,he,hn,?_,?_⟩
  · intro hz
    apply hx
    unfold Z₀ D₀ k₀ t₀ at hz
    linear_combination hz
  intro h₀
  apply hy
  unfold N₀ M₀ k₀ t₀ at h₀
  linear_combination h₀

end Chart
end Twin


namespace Twin.Chart
open Filter
variable {E : Axes z} {b c p q : ℂ} (D : Chart h z E b c p q)
include D

lemma generic_hinge : ∀ᶠ s in cofinite, hinge b c p q s ≠ 0 := by
  have hh : Scalar (hinge b c p q) :=
    ((Scalar.const _).mul (((Scalar.const b).mul Scalar.param).sub (Scalar.const q))).sub
      (((Scalar.const p).sub Scalar.param).mul (Scalar.const _))
  by_cases hq : q = 1
  · exact hh.generic_ne (u := 0) (by rw [at_zero]; exact neg_ne_zero.mpr (D.q_one hq).2)
  apply hh.generic_ne (u := p)
  rw [hinge,sub_self,zero_mul,sub_zero]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr D.gap) (sub_ne_zero.mpr hq))
    (sub_ne_zero.mpr (sub_ne_zero.mp D.sig).symm)

lemma ordinary_points : ∀ᶠ s in cofinite, ∀ᶠ i in cofinite, Independent b c p q s i := by
  filter_upwards [D.generic_hinge,Secant.generic_ne p,Secant.generic_ne (p+σ b p q)] with s hh hp hs
  filter_upwards [Secant.generic_ne 0,Secant.generic_ne p,Homogeneous.nondegenerate D s]
    with i hi he hn
  exact D.ordinary (sub_ne_zero.mpr hp.symm)
    (by rw [Homogeneous.den_zero]; exact sub_ne_zero.mpr hs.symm) hh hi (sub_ne_zero.mpr he.symm) hn

end Twin.Chart


namespace Twin

lemma fixed_d (b p q : ℂ) : D₀ b p q 0 = -K b p q := by
  unfold D₀ K t₀ k₀
  ring

lemma fixed_m (b p q : ℂ) : M₀ b p q 0 = -pointCost b p q := by
  unfold M₀ pointCost t₀ k₀
  ring

end Twin

end
end G10
end QR3
end PU2
