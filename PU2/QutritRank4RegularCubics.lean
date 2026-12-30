module

public import PU2.QutritRank4SplitWords

@[expose] public section


/-!
# Cubic compatibility for a regular binary letter

Two associativity equations determine the same possible value of zyz.
Eliminating this value gives a scalar identity for every choice of six
cubic coordinates. This treats dependent and independent mixed letters
in a common calculation, including repeated roots of the binary form.
-/

namespace PU2
namespace QSkew
open QBranch QBoundary QWord
noncomputable section

variable {E : Type*} [Ring E] [Algebra ℂ E] {x y z : E}
    {a b U V A k m n p q : ℂ}

structure Regular (x y z : E) (a b U V A k m n p q : ℂ) : Prop where
  comm : x*y = y*x
  yy : Recurs x y a b
  zx : z*x = U • (x*z) + V • (y*z) + m • (x*x) + n • (x*y)
  zz : z*z = A • (x*z) + k • (y*z) + p • (x*x) + q • (x*y)

lemma Model.regular (D : Model x y z (monic a b) ⟨U,V⟩ ⟨A,k⟩ (flat m n) (flat p q)) :
    Regular x y z a b U V A k m n p q := by
  refine ⟨D.comm,D.recurs,?_,?_⟩
  · rw [D.zx]
    simp only [Lin.val,Quad.val,flat,add_mul,smul_mul_assoc,zero_smul,add_zero,add_assoc]
  · rw [D.zz]
    simp only [Lin.val,Quad.val,flat,add_mul,smul_mul_assoc,zero_smul,add_zero,add_assoc]

structure Read3 (f : E →ₗ[ℂ] ℂ) (x y z : E) (s t j r l w : ℂ) : Prop where
  xxx : f (x*(x*x)) = s
  yxx : f (y*(x*x)) = t
  xxz : f (x*(x*z)) = j
  yxz : f (y*(x*z)) = r
  xzy : f (x*(z*y)) = l
  yzy : f (y*(z*y)) = w

lemma IndependentSix.read3 (H : IndependentSix (cubicList x y z y)) (s t j r l w : ℂ) :
    ∃ f : E →ₗ[ℂ] ℂ, Read3 f x y z s t j r l w := by
  obtain ⟨f,h₀,h₁,h₂,h₃,h₄,h₅⟩ := H s t j r l w
  exact ⟨f,h₀,h₁,h₂,h₃,h₄,h₅⟩

variable {f : E →ₗ[ℂ] ℂ} {s t j r l w : ℂ}

namespace Read3
variable (F : Read3 f x y z s t j r l w) (R : Regular x y z a b U V A k m n p q)
include F R

lemma xxy : f (x*(x*y)) = t := by rw [R.comm,← move R.comm,F.yxx]
lemma xyx : f (x*(y*x)) = t := by rw [← move R.comm,F.yxx]
lemma xyz : f (x*(y*z)) = r := by rw [← move R.comm,F.yxz]
lemma yyx : f (y*(y*x)) = a*t + b*s := by
  rw [R.yy.step R.comm,map_add,map_smul,map_smul,F.yxx,F.xxx,smul_eq_mul,smul_eq_mul]

lemma yxy : f (y*(x*y)) = a*t + b*s := by rw [R.comm,F.yyx R]

lemma yyz : f (y*(y*z)) = a*r + b*j := by
  rw [R.yy.step R.comm,map_add,map_smul,map_smul,F.yxz,F.xxz,smul_eq_mul,smul_eq_mul]

lemma xzx : f (x*(z*x)) = U*j+V*r+m*s+n*t := by
  rw [R.zx]
  simp only [mul_add,mul_smul_comm,map_add,map_smul,smul_eq_mul,
    F.xxx,F.xxy R,F.xxz,F.xyz R]

lemma yzx : f (y*(z*x)) = U*r+V*(a*r+b*j)+m*t+n*(a*t+b*s) := by
  rw [R.zx]
  simp only [mul_add,mul_smul_comm,map_add,map_smul,smul_eq_mul,
    F.yxx,F.yxy R,F.yxz,F.yyz R]

lemma xzz : f (x*(z*z)) = A*j+k*r+p*s+q*t := by
  rw [R.zz]
  simp only [mul_add,mul_smul_comm,map_add,map_smul,smul_eq_mul,
    F.xxx,F.xxy R,F.xxz,F.xyz R]

lemma yzz : f (y*(z*z)) = A*r+k*(a*r+b*j)+p*t+q*(a*t+b*s) := by
  rw [R.zz]
  simp only [mul_add,mul_smul_comm,map_add,map_smul,smul_eq_mul,
    F.yxx,F.yxy R,F.yxz,F.yyz R]

lemma zxx : f (z*(x*x)) = U*(U*j+V*r+m*s+n*t) +
    V*(U*r+V*(a*r+b*j)+m*t+n*(a*t+b*s))+m*s+n*t := by
  rw [← mul_assoc,R.zx]
  simp only [add_mul,smul_mul_assoc,mul_assoc,map_add,map_smul,smul_eq_mul,
    F.xzx R,F.yzx R,F.xxx,F.xyx R]

lemma zxy : f (z*(x*y)) = U*l+V*w+m*t+n*(a*t+b*s) := by
  rw [← mul_assoc,R.zx]
  simp only [add_mul,smul_mul_assoc,mul_assoc,map_add,map_smul,smul_eq_mul,
    F.xzy,F.yzy,F.xxy R,← move R.comm,F.yxy R]

lemma zxz : f (z*(x*z)) = U*(A*j+k*r+p*s+q*t) +
    V*(A*r+k*(a*r+b*j)+p*t+q*(a*t+b*s))+m*j+n*r := by
  rw [← mul_assoc,R.zx]
  simp only [add_mul,smul_mul_assoc,mul_assoc,map_add,map_smul,smul_eq_mul,
    F.xzz R,F.yzz R,F.xxz,F.xyz R]

lemma zzx : f (z*(z*x)) = A*(U*j+V*r+m*s+n*t) +
    k*(U*r+V*(a*r+b*j)+m*t+n*(a*t+b*s))+p*s+q*t := by
  rw [← mul_assoc,R.zz]
  simp only [add_mul,smul_mul_assoc,mul_assoc,map_add,map_smul,smul_eq_mul,
    F.xzx R,F.yzx R,F.xxx,F.xyx R]

lemma zzz : f (z*(z*z)) = A*(A*j+k*r+p*s+q*t) +
    k*(A*r+k*(a*r+b*j)+p*t+q*(a*t+b*s))+p*j+q*r := by
  rw [← mul_assoc,R.zz]
  simp only [add_mul,smul_mul_assoc,mul_assoc,map_add,map_smul,smul_eq_mul,
    F.xzz R,F.yzz R,F.xxz,F.xyz R]

omit F in
lemma reductionX : f (z*(z*x)) =
    U*f (z*(x*z)) + V*f (z*(y*z)) + m*f (z*(x*x)) + n*f (z*(x*y)) := by
  rw [R.zx]
  simp only [mul_add,mul_smul_comm,map_add,map_smul,smul_eq_mul]

omit F in
lemma reductionZ : f (z*(z*z)) =
    A*f (z*(x*z)) + k*f (z*(y*z)) + p*f (z*(x*x)) + q*f (z*(x*y)) := by
  rw [R.zz]
  simp only [mul_add,mul_smul_comm,map_add,map_smul,smul_eq_mul]

end Read3

/-- The expression is the common left side of the two overlap equations
after eliminating the coefficient of zyz. -/
def constraint (a b U V A k m n p q s t j r l w : ℂ) : ℂ :=
  let zxx := U*(U*j+V*r+m*s+n*t) + V*(U*r+V*(a*r+b*j)+m*t+n*(a*t+b*s))+m*s+n*t
  let zxy := U*l+V*w+m*t+n*(a*t+b*s)
  let zxz := U*(A*j+k*r+p*s+q*t) + V*(A*r+k*(a*r+b*j)+p*t+q*(a*t+b*s))+m*j+n*r
  let zzx := A*(U*j+V*r+m*s+n*t) + k*(U*r+V*(a*r+b*j)+m*t+n*(a*t+b*s))+p*s+q*t
  let zzz := A*(A*j+k*r+p*s+q*t) + k*(A*r+k*(a*r+b*j)+p*t+q*(a*t+b*s))+p*j+q*r
  k*(zzx-U*zxz-m*zxx-n*zxy) - V*(zzz-A*zxz-p*zxx-q*zxy)

def Compatible (a b U V A k m n p q : ℂ) : Prop :=
  ∀ s t j r l w : ℂ, constraint a b U V A k m n p q s t j r l w = 0

lemma Regular.compatible (R : Regular x y z a b U V A k m n p q)
    (hi : IndependentSix (cubicList x y z y)) : Compatible a b U V A k m n p q := by
  intro s t j r l w
  obtain ⟨f,F⟩ := hi.read3 s t j r l w
  unfold constraint
  rw [← F.zxx R,← F.zxy R,← F.zxz R,← F.zzx R,← F.zzz R,Read3.reductionX (f := f) R,Read3.reductionZ (f := f) R]
  ring

variable {h : TwoQuditOp 3} {e : Frame}

abbrev MonoTable (h : TwoQuditOp 3) (e : Frame) (a b U V A k m n p q : ℂ) :=
  Table h e (monic a b) ⟨U,V⟩ ⟨A,k⟩ (flat m n) (flat p q)

lemma compatible_monic (D : MonoTable h e a b U V A k m n p q) (H : Forced h) :
    Compatible a b U V A k m n p q :=
  D.model.regular.compatible (H.independent D.monic_three)

lemma scalar_monic (D : MonoTable h e a b U V A k m n p q) {t z : ℂ}
    (ht : t^2 = a*t+b)
    (hx : z = (U+V*t)*z + (m+n*t)) (hz : z*z = (A+k*t)*z + (p+q*t)) : False := by
  apply D.excludes 1 t z (Or.inl one_ne_zero)
  · simp only [monic,Quad.atPair]
    linear_combination ht
  · simpa [Lin.atPair,flat,Quad.atPair] using hx
  · simpa [Lin.atPair,flat,Quad.atPair] using hz

lemma dependent_zero (D : MonoTable h e a b 0 0 A k m n p q)
    (hc : Compatible a b 0 0 A k m n p q) (hk : k ≠ 0) : False := by
  obtain ⟨t,ht⟩ := root_monic a b
  have he := hc 1 t 0 0 0 0
  unfold constraint at he
  apply scalar_monic D (z := m+n*t) ht (by ring)
  apply mul_left_cancel₀ hk
  linear_combination -he - k*(k*n-n^2)*ht

lemma dependent_nonzero (D : MonoTable h e a b U 0 A k m n p q)
    (hc : Compatible a b U 0 A k m n p q) (hk : k ≠ 0) (hu : U ≠ 0) : False := by
  have hn : n = 0 := by
    have he := hc 0 0 0 0 1 0
    unfold constraint at he
    apply mul_left_cancel₀ (mul_ne_zero hk hu)
    linear_combination -he
  subst n
  have hU : U = 1 := by
    have he := hc 0 0 0 1 0 0
    unfold constraint at he
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hk hk) hu)
    linear_combination -he
  subst U
  have hm : m = 0 := by
    have he := hc 0 0 1 0 0 0
    unfold constraint at he
    apply mul_left_cancel₀ hk
    linear_combination -he/2
  subst m
  obtain ⟨t,ht⟩ := root_monic a b
  obtain ⟨w,hw⟩ := scalar_square (A+k*t) (p+q*t)
  exact scalar_monic D ht (z := w) (by ring) hw

theorem no_dependent (D : MonoTable h e a b U 0 A k m n p q)
    (H : Forced h) (hk : k ≠ 0) : False := by
  have hc := compatible_monic D H
  by_cases hu : U = 0
  · subst U
    exact dependent_zero D hc hk
  exact dependent_nonzero D hc hk hu


namespace Compatible
variable (hc : Compatible a b 0 1 0 k m n p q)
include hc

lemma q_eq : q = k*n := by
  have he := hc 0 0 0 0 0 1
  unfold constraint at he
  linear_combination he

lemma p_eq : p = (p-k*m)*b := by
  have he := hc 0 0 1 0 0 0
  unfold constraint at he
  linear_combination -he

lemma aq : q = (p-k*m)*a := by
  have he := hc 0 0 0 1 0 0
  unfold constraint at he
  linear_combination -he

lemma at_root {t : ℂ} (ht : t^2 = a*t+b) :
    k^2*t*(m+n*t) + k*(1-t)*(p+q*t) + (p-k*m)*(1+t)*(m+n*t) = 0 := by
  have he := hc 1 t 0 0 0 0
  have hq := q_eq hc
  subst q
  simp only [constraint,mul_one,← ht] at he
  linear_combination he

lemma p_root {t : ℂ} (ht : t^2 = a*t+b) : p+q*t = (p-k*m)*t^2 := by
  linear_combination p_eq hc + t * aq hc - (p-k*m) * ht

lemma f_root {t : ℂ} (ht : t^2 = a*t+b) : k*(m+n*t) = (p-k*m)*(t^2-1) := by
  linear_combination p_root hc ht - t * q_eq hc

lemma obstruction {t : ℂ} (ht : t^2 = a*t+b) :
    (t-1)*((p-k*m)^2*(1+t)^2+(p-k*m)*k^2*t) = 0 := by
  linear_combination k * at_root hc ht - (k^2*t+(p-k*m)*(1+t))*f_root hc ht -
    k^2*(1-t)*p_root hc ht

end Compatible

lemma mono_one (D : MonoTable h e a b 0 1 0 k m n p q)
    (ht : 1 = a+b) (hf : m+n = 0) : False := by
  obtain ⟨z,hz⟩ := scalar_square k (p+q)
  exact scalar_monic D (t := 1) (z := z) (by simpa using ht)
    (by simp [hf]) (by simpa using hz)

lemma zero_square_coeff (D : MonoTable h e a b 0 1 0 k m n p q)
    (hc : Compatible a b 0 1 0 k m n p q) : k = 0 := by
  by_contra hk
  obtain ⟨t,ht⟩ := root_monic a b
  have hf := Compatible.f_root hc ht
  have hp := Compatible.p_root hc ht
  have he := Compatible.obstruction hc ht
  by_cases ht₁ : t = 1
  · subst t
    have hn : m+n = 0 := by
      apply mul_left_cancel₀ hk
      linear_combination hf
    exact mono_one D (by simpa using ht) hn
  have hh := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr ht₁)
  apply scalar_monic D (z := -((p-k*m)*(1+t))/k) ht
  · field_simp
    linear_combination -hf
  · field_simp
    linear_combination hh - k^2*hp

theorem reduction_zero (D : MonoTable h e a b 0 1 0 k m n p q) (H : Forced h) :
    k = 0 ∧ p = 0 ∧ q = 0 := by
  have hc := compatible_monic D H
  have hk := zero_square_coeff D hc
  subst k
  have hq := Compatible.q_eq hc
  simp only [zero_mul] at hq
  subst q
  refine ⟨rfl,?_,rfl⟩
  by_contra hp
  have hb : b = 1 := by
    apply mul_left_cancel₀ hp
    linear_combination -Compatible.p_eq hc
  have ha : a = 0 := by
    apply mul_left_cancel₀ hp
    linear_combination -Compatible.aq hc
  subst a b
  apply mono_one D (by ring)
  have he := Compatible.at_root hc (t := 1) (by ring)
  apply mul_left_cancel₀ hp
  linear_combination he/2

def ResidualCase : Prop :=
  ∃ (h : TwoQuditOp 3) (e : Frame) (a b m n : ℂ),
    Forced h ∧ MonoTable h e a b 0 1 0 0 m n 0 0

theorem regular_residual (hr : RegularCase) : ResidualCase := by
  obtain ⟨h,e,a,b,A,k,m,n,p,q,⟨U,V⟩,H,D,ht⟩ := hr
  rcases ht with ⟨hv,hk⟩ | ⟨hl,hA⟩
  · change V = 0 at hv
    subst V
    exact (no_dependent D H hk).elim
  · obtain ⟨hu,hv⟩ : U = 0 ∧ V = 1 := Lin.mk.injEq .. |>.mp hl
    subst U V A
    obtain ⟨hk,hp,hq⟩ := reduction_zero D H
    subst k p q
    exact ⟨h,e,a,b,m,n,H,D⟩

end
end QSkew
end PU2
