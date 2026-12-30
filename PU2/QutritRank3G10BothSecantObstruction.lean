module

public import PU2.QutritRank3G10BothSecantLines
public import PU2.QutritRank3G10BothKernelsException

@[expose] public section


/-!
# A scalar obstruction to extension along a pencil

At an ordinary fixed endpoint the first equation fixes the multiplier
of a prescribed line, unless both sides vanish. In that event a
nonzero prescribed yR fixes it by the second equation. Testing the
resulting polynomial at i = p then leaves only a comparison of two
affine polynomials. No division by the first coordinate is used.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Filter
namespace Twin
open Homogeneous
variable {E : Axes z} {a b c p q s i x₀ y₀ μ : ℂ}

def firstCoeff (b c p q x y i : ℂ) := c * D₀ b p q i * x + M₀ b p q i * (y-x)
def secondCoeff (b c p q x y i : ℂ) := N₀ b c p q i*y+p*Z₀ b c p q i*x
def atP (b c p q x y : ℂ) := c*(p-1)*x+(q-b)*(y-x)
def atInf (b c x y : ℂ) := -(b-1)*(c*x+b*(y-x))
def collision (b p q s : ℂ) := q*(b*s-q)+b*den b p q s 0

lemma first_form (b c p q x y i : ℂ) :
    firstCoeff b c p q x y i = atP b c p q x y * t₀ b q i + atInf b c x y * k₀ p i := by
  unfold firstCoeff D₀ M₀ atP atInf
  ring

def obstructionAt (b c p q s x y a i : ℂ) :=
  den b p q s i * firstCoeff b c p q x y i * a - k₀ p i * A₀ b c p q s i

/-- Use the second equation only on a line with prescribed yR.
The zero value of μ makes this extra condition vacuous. -/
def fixedClause (b c p q s x y μ a : ℂ) :=
  obstructionAt b c p q s x y a 0 = 0 ∧
  (A₀ b c p q s 0 = 0 → μ ≠ 0 →
    den b p q s 0 * secondCoeff b c p q x y 0 * a + p*c*B₀ b c p q s 0*μ = 0)

def Reject (b c p q s x y μ i : ℂ) : Prop :=
  ∀ a, fixedClause b c p q s x y μ a → obstructionAt b c p q s x y a i = 0 → False

structure PencilData (b c p q s : ℂ) : Prop where
  ss : σ b p q ≠ 0
  nc : c ≠ 0
  np : p ≠ 0
  tilt : b ≠ 1
  gap : p ≠ 1
  ng : p-s ≠ 0
  at0 : den b p q s 0 ≠ 0
  atp : den b p q s p ≠ 0
  rank : hinge b c p q s ≠ 0
  coll : collision b p q s ≠ 0 ∨ s = 0

lemma scalar_obs (b c p q s x y a : ℂ) : Scalar (obstructionAt b c p q s x y a) := by
  have hi : Scalar (den b p q s) :=
    ((Scalar.const _).mul (Scalar.param.sub (Scalar.const 1))).sub (Scalar.const _)
  have ht : Scalar (t₀ b q) := ((Scalar.const b).mul Scalar.param).sub (Scalar.const q)
  have hk : Scalar (k₀ p) := (Scalar.const p).sub Scalar.param
  have ha : Scalar (A₀ b c p q s) :=
    ((Scalar.const _).mul ht).sub ((Scalar.const _).mul hi)
  have hf : Scalar (firstCoeff b c p q x y) := by
    have he : firstCoeff b c p q x y = fun i =>
        atP b c p q x y * t₀ b q i + atInf b c x y * k₀ p i := funext (first_form _ _ _ _ _ _)
    rw [he]
    exact ((Scalar.const _).mul ht).add ((Scalar.const _).mul hk)
  exact ((hi.mul hf).mul (Scalar.const a)).sub (hk.mul ha)

namespace PencilData
variable (H : PencilData b c p q s)
include H

lemma not_both : A₀ b c p q s 0 ≠ 0 ∨ B₀ b c p q s 0 ≠ 0 := by
  by_contra! hh
  have he := matrix_second b c p q s 1
  rw [hh.1,hh.2,mul_zero,mul_zero,sub_zero,mul_one] at he
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr H.ng) H.nc) H.rank he.symm

lemma accident (hc : collision b p q s = 0) : A₀ b c p q s 0 ≠ 0 := by
  intro he
  have hq : q ≠ 0 := by
    intro hq
    rw [A₀,t₀,hq,mul_zero,sub_zero,mul_zero,zero_sub,neg_eq_zero] at he
    have hh := H.at0
    rw [hq] at hh
    exact mul_ne_zero (sub_ne_zero.mpr H.tilt) hh he
  have ha : A₀ b c p q s 1 = 0 := by
    apply mul_left_cancel₀ hq
    unfold collision den scale at hc
    unfold A₀ den scale t₀ at he ⊢
    linear_combination (q-b)*he - (b-1)*hc
  have ht := matrix_second b c p q s 1
  rw [he,ha,zero_mul,mul_zero,sub_zero,mul_one] at ht
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr H.ng) H.nc) H.rank ht.symm

lemma rigid (hk : A₀ b c p q s 0 ≠ 0 ∨ firstCoeff b c p q x₀ y₀ 0 ≠ 0 ∨ μ ≠ 0)
    {a d : ℂ} (ha : fixedClause b c p q s x₀ y₀ μ a) (hd : fixedClause b c p q s x₀ y₀ μ d) :
    a = d := by
  have h₁ := ha.1
  have h₂ := hd.1
  unfold obstructionAt k₀ at h₁ h₂
  rw [sub_zero] at h₁ h₂
  by_cases hh : firstCoeff b c p q x₀ y₀ 0 = 0
  · rw [hh,mul_zero,zero_mul,zero_sub,neg_eq_zero] at h₁
    have hv := (mul_eq_zero.mp h₁).resolve_left H.np
    have hn := (hk.resolve_left (not_ne_iff.mpr hv)).resolve_left (not_ne_iff.mpr hh)
    have h₃ := ha.2 hv hn
    have h₄ := hd.2 hv hn
    have ht := H.not_both.resolve_left (not_ne_iff.mpr hv)
    have hy : den b p q s 0 * secondCoeff b c p q x₀ y₀ 0 ≠ 0 := by
      intro hz
      rw [hz,zero_mul,zero_add] at h₃
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero H.np H.nc) ht) hn h₃
    apply mul_left_cancel₀ hy
    linear_combination h₃ - h₄
  apply mul_left_cancel₀ (mul_ne_zero H.at0 hh)
  linear_combination h₁ - h₂


lemma obstruction (h₀ : A₀ b c p q s 0 ≠ 0 ∨ firstCoeff b c p q x₀ y₀ 0 ≠ 0 ∨ μ ≠ 0)
    (hp : collision b p q s ≠ 0 ∨ atP b c p q x₀ y₀ ≠ 0) :
    ∀ᶠ i in cofinite, Reject b c p q s x₀ y₀ μ i := by
  by_cases ht : ∃ a, fixedClause b c p q s x₀ y₀ μ a
  · obtain ⟨d,hd⟩ := ht
    have hn : ∀ᶠ i in cofinite, obstructionAt b c p q s x₀ y₀ d i ≠ 0 := by
      apply Secant.generic (scalar_obs _ _ _ _ _ _ _ _)
      intro hh
      have he := hh p
      rw [obstructionAt,first_form,k₀,sub_self,mul_zero,add_zero,zero_mul,sub_zero] at he
      have h₁ : t₀ b q p ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp H.ss).symm
      have hz : atP b c p q x₀ y₀ * d = 0 := by
        apply mul_left_cancel₀ (mul_ne_zero H.atp h₁)
        linear_combination he
      have hl : den b p q s 0 * (atInf b c x₀ y₀*d + (b-1)) = (p-s)*c*q := by
        have h₂ := hh 0
        rw [obstructionAt,first_form,A₀,t₀,k₀,mul_zero,zero_sub,sub_zero] at h₂
        apply mul_left_cancel₀ H.np
        linear_combination h₂ + den b p q s 0*q*hz
      rcases hp with hc|hc
      · have ht : den b p q s 1 * (atInf b c x₀ y₀*d + (b-1)) = -(p-s)*c*(b-q) := by
          have h₂ := hh 1
          rw [obstructionAt,first_form,A₀,t₀,k₀,mul_one] at h₂
          apply mul_left_cancel₀ (sub_ne_zero.mpr H.gap)
          linear_combination h₂ - den b p q s 1*(b-q)*hz
        apply mul_ne_zero (mul_ne_zero H.ng H.nc) hc
        unfold collision
        have hΔ : den b p q s 1 = den b p q s 0 + (b*s-q) := by unfold den scale; ring
        rw [hΔ] at ht
        linear_combination den b p q s 0 * ht - (den b p q s 0 + (b*s-q)) * hl
      have hd₀ := (mul_eq_zero.mp hz).resolve_left hc
      have h₀' : A₀ b c p q s 0 = 0 := by
        rw [A₀,t₀,mul_zero]
        rw [hd₀] at hl
        linear_combination -hl
      have h₁' : A₀ b c p q s 1 = 0 := by
        have h₂ := hh 1
        rw [obstructionAt,hd₀,mul_zero,zero_sub,neg_eq_zero] at h₂
        exact (mul_eq_zero.mp h₂).resolve_left (sub_ne_zero.mpr H.gap)
      have ht := matrix_second b c p q s 1
      rw [h₁',h₀',zero_mul,mul_zero,sub_zero,mul_one] at ht
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr H.ng) H.nc) H.rank ht.symm
    filter_upwards [hn] with i hi a ha he
    rw [H.rigid h₀ ha hd] at he
    exact hi he
  exact Eventually.of_forall fun _ a ha => (ht ⟨a,ha⟩).elim

/-- The vertical binary ray. -/
lemma at_axis (hg : A₀ b c p q s 0 ≠ 0 ∨ s = 0) : ∀ᶠ i in cofinite, Reject b c p q s 0 1 0 i := by
  apply H.obstruction
  · by_cases hc : collision b p q s = 0
    · exact Or.inl (H.accident hc)
    rcases hg with hg|hz
    · exact Or.inl hg
    right
    left
    rw [firstCoeff,fixed_m,mul_zero,zero_add,sub_zero,mul_one]
    subst s
    unfold collision at hc
    rw [den_zero] at hc
    intro hh
    apply hc
    unfold pointCost at hh
    unfold σ
    linear_combination hh
  rcases H.coll with hc|hs
  · exact Or.inl hc
  by_cases hc : collision b p q s = 0
  · right
    intro hx
    rw [atP,mul_zero,zero_add,sub_zero,mul_one,sub_eq_zero] at hx
    subst s q
    unfold collision at hc
    rw [den_zero,σ] at hc
    have hb : b ≠ 0 := by
      intro he
      apply H.ss
      rw [σ,he,zero_mul,sub_zero]
    apply mul_ne_zero (mul_ne_zero hb H.np) (sub_ne_zero.mpr H.tilt)
    linear_combination -hc
  exact Or.inl hc


/-- The nonzero slope forced by the local equations for U and V. -/
lemma second_ray (hy : y₀ ≠ 0) (hh : (b-1)*(y₀-1) = c*(p-1)) :
    ∀ᶠ i in cofinite, Reject b c p q s 1 y₀ (y₀/(y₀-1)) i := by
  have hd : y₀-1 ≠ 0 := right_ne_zero_of_mul (hh.trans_ne
    (mul_ne_zero H.nc (sub_ne_zero.mpr H.gap)))
  apply H.obstruction (.inr (.inr (div_ne_zero hy hd)))
  by_cases hc : collision b p q s = 0
  · right
    intro he
    have hq : q = 1 := by
      apply sub_eq_zero.mp
      apply mul_right_cancel₀ hd
      rw [atP] at he
      linear_combination he + hh
    have hs := H.coll.resolve_left (not_ne_iff.mpr hc)
    have ht := mul_ne_zero (sub_ne_zero.mpr H.tilt) H.ss
    apply ht
    unfold collision at hc
    rw [hs,hq,den_zero] at hc
    rw [hq]
    unfold σ at hc ⊢
    linear_combination hc
  exact Or.inl hc

lemma base_ray (ha : A₀ b c p q s 0 ≠ 0) (hc : collision b p q s ≠ 0) :
    ∀ᶠ i in cofinite, Reject b c p q s 1 0 0 i :=
  H.obstruction (.inl ha) (.inl hc)

lemma at_zero_ray (hs : s = 0) (hr : revCost b c q = 0) :
    ∀ᶠ i in cofinite, Reject b c p q s 1 0 0 i := by
  subst s
  have hn : collision b p q 0 ≠ 0 := by
    intro he
    have ht := cost_eq hr p
    rw [show edgeCost b c p q = -hinge b c p q 0 by rw [at_zero,neg_neg]] at ht
    have hh : pointCost b p q = 0 := by
      unfold collision at he
      rw [den_zero] at he
      unfold pointCost
      unfold σ at he
      linear_combination -he
    have hb : b-q ≠ 0 := by
      intro hb
      apply pow_ne_zero 2 (sub_ne_zero.mpr H.tilt)
      unfold revCost at hr
      rw [← sub_eq_zero.mp hb,sub_self,mul_zero,zero_add] at hr
      exact hr
    rw [hh,mul_zero] at ht
    exact mul_ne_zero hb (neg_ne_zero.mpr H.rank) ht
  apply H.obstruction _ (.inl hn)
  by_contra! hh
  obtain ⟨ha,hb,_⟩ := hh
  rw [firstCoeff,fixed_d,fixed_m] at hb
  rw [A₀,den_zero,t₀] at ha
  have h₁ : c*p*q = (b-1)*(p+σ b p q) := by linear_combination ha
  have h₂ : c*K b p q = pointCost b p q := by linear_combination -hb
  have hq : q ≠ 0 := by
    intro hq
    rw [hq,mul_zero] at h₁
    apply mul_ne_zero (sub_ne_zero.mpr H.tilt) H.at0
    rw [den_zero,sub_zero,hq,← h₁]
  have hK : K b p q ≠ 0 := by
    intro hk
    apply H.atp
    unfold den scale
    unfold K at hk
    linear_combination -hk
  apply mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr H.tilt) H.nc) hK
  unfold revCost at hr
  simp only [K,pointCost,σ] at h₁ h₂ ⊢
  linear_combination p*q*hr + (b-1)*h₂ - (q-b)*h₁

end PencilData

namespace Chart
variable (D : Chart h z E b c p q)
include D

lemma target_data (ht : edgeCost b c p q ≠ 0) (hd : den b p q 0 0 ≠ 0) :
    PencilData b c p q 0 := by
  refine ⟨D.sig,D.nc,D.np,D.tilt,D.gap,by simpa using D.np,hd,?_,?_,Or.inr rfl⟩
  · rw [show den b p q 0 p = -K b p q by unfold den scale K; ring]
    exact neg_ne_zero.mpr D.K_ne
  rw [at_zero]
  exact neg_ne_zero.mpr ht

lemma generic_data : ∀ᶠ s in cofinite, PencilData b c p q s ∧
    collision b p q s ≠ 0 ∧ A₀ b c p q s 0 ≠ 0 := by
  have hm (i : ℂ) : Scalar fun s => den b p q s i :=
    ((((Scalar.const b).mul Scalar.param).sub (Scalar.const q)).mul (Scalar.const (i-1))).sub
      ((Scalar.const (b-1)).mul ((Scalar.const p).sub Scalar.param))
  have he : den b p q p 0 ≠ 0 := by
    rw [den_zero,add_comm,add_sub_cancel_right]
    exact D.sig
  have hx : ∀ᶠ s in cofinite, den b p q s p ≠ 0 :=
    (hm p).generic_ne (u := 0) (by
      rw [show den b p q 0 p = -K b p q by unfold den scale K; ring]
      exact neg_ne_zero.mpr D.K_ne)
  have ha : Scalar fun s => A₀ b c p q s 0 := by
    simp only [A₀,neg_sub]
    exact (((Scalar.param.sub (Scalar.const p)).mul (Scalar.const c)).mul (Scalar.const (t₀ b q 0))).sub
      ((Scalar.const _).mul (hm _))
  have ht : A₀ b c p q p 0 ≠ 0 := by
    rw [A₀,sub_self,neg_zero,zero_mul,zero_mul,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr D.tilt) he)
  have hc : Scalar (collision b p q) :=
    ((Scalar.const q).mul (((Scalar.const b).mul Scalar.param).sub (Scalar.const q))).add
      ((Scalar.const b).mul (hm 0))
  have hn : ∀ᶠ s in cofinite, collision b p q s ≠ 0 := by
    apply Secant.generic hc
    intro hh
    have h₁ := hh p
    have h₂ := hh 0
    rw [collision,den_zero] at h₁ h₂
    have hb : b ≠ 0 := by
      intro hb
      apply pow_ne_zero 2 D.sig
      rw [hb] at h₁ ⊢
      unfold σ at h₁ ⊢
      linear_combination -h₁
    have hq : q = 1 := by
      apply sub_eq_zero.mp
      apply mul_left_cancel₀ (mul_ne_zero hb D.np)
      linear_combination h₁ - h₂
    apply mul_ne_zero (sub_ne_zero.mpr D.tilt) D.sig
    rw [hq] at h₁ ⊢
    unfold σ at h₁ ⊢
    linear_combination h₁
  filter_upwards [D.generic_hinge,(hm 0).generic_ne he,hx,hn,ha.generic_ne ht,
    Secant.generic_ne p] with s h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨⟨D.sig,D.nc,D.np,D.tilt,D.gap,sub_ne_zero.mpr h₆.symm,h₂,h₃,h₁,Or.inl h₄⟩,h₄,h₅⟩

end Chart
end Twin

end
end G10
end QR3
end PU2
