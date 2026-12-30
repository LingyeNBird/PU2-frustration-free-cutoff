module

public import PU2.QutritRank4SkewSpans

@[expose] public section


/-!
# Probing quartic relations in the square-zero case

Given any two coordinate targets, some nontrivial linear combination
is realized by a functional on the six quartic words. This follows
from the five-dimensional image and rank-nullity. We use targets with
zero entries in the second, fourth and sixth positions. No division
in a quadratic quotient is needed.
-/

namespace PU2
namespace QSkew
open QBranch QBoundary QWord
noncomputable section

variable {h : TwoQuditOp 3} {e : Frame}

def probeMap (w : Fin 6 → WAlg h) (s t : Qudit 6) :
    (GS h 4 × ℂ × ℂ) →ₗ[ℂ] Qudit 6 where
  toFun v := coordinates 4 w v.1 - (v.2.1 • s + v.2.2 • t)
  map_add' a b := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,add_smul]
    abel
  map_smul' c a := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_sub,smul_add,smul_smul,
      RingHom.id_apply,smul_eq_mul]

lemma Forced.probes (H : Forced h) {w : Fin 6 → WAlg h} (hw : Covers h 4 w)
    (s t : Qudit 6) : ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧
      ∃ f : WAlg h →ₗ[ℂ] ℂ, ∀ i, f (w i) = a*s i + b*t i := by
  have hn : LinearMap.ker (probeMap w s t) ≠ ⊥ := by
    intro hz
    have ht := LinearMap.finrank_range_add_finrank_ker (probeMap w s t)
    have hl := Submodule.finrank_le (LinearMap.range (probeMap w s t))
    rw [Module.finrank_fin_fun] at hl
    rw [hz,finrank_bot,Module.finrank_prod,Module.finrank_prod,Module.finrank_self,
      H.four] at ht
    omega
  obtain ⟨⟨Φ,a,b⟩,hm,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have he : coordinates 4 w Φ = a • s + b • t := sub_eq_zero.mp (LinearMap.mem_ker.mp hm)
  refine ⟨a,b,?_,coeffAt (singleton h 4 Φ) 0 ![],fun i => congrFun he i⟩
  by_contra! hz
  rw [hz.1,hz.2,zero_smul,zero_smul,zero_add] at he
  have h₀ := hw.injective (he.trans (map_zero _).symm)
  exact hne (by rw [hz.1,hz.2,h₀]; rfl)

variable {E : Type*} [Ring E] [Algebra ℂ E] {x y z : E} {f : E →ₗ[ℂ] ℂ}
    {a b A B P Q s t u : ℂ}

/-- Regular x, square-zero y. This order exchanges the first two letters
in the table, so the free last pair is zx. -/
structure SquareRules (x y z : E) (a b A B P Q : ℂ) : Prop where
  comm : x*y = y*x
  sq : y*y = 0
  zy : z*y = -(y*z) + a • (x*y) + b • (x*x)
  zz : z*z = A • (x*z) + B • (y*z) + P • (x*x) + Q • (x*y)
  nb : b ≠ 0
  nA : A ≠ 0

lemma Model.square_rules {m : Lin} {p q : Quad}
    (D : Model y x z sqX ⟨-1,0⟩ m p q) (hb : p.c ≠ 0) (hA : m.b ≠ 0) :
    SquareRules x y z p.b p.c m.b m.a q.c q.b := by
  refine ⟨D.comm.symm,D.xx,?_,?_,hb,hA⟩
  · rw [D.square_mixed rfl,D.comm,neg_one_smul]
  · rw [D.zz]
    simp only [Lin.val,Quad.val,add_mul,smul_mul_assoc,D.xx,D.comm,smul_zero,zero_add]
    abel

/-- A cubic functional supported on the three coordinates beginning in x. -/
structure Probe (f : E →ₗ[ℂ] ℂ) (x y z : E) (s t u : ℂ) : Prop where
  xxx : f (x*(x*x)) = s
  yxx : f (y*(x*x)) = 0
  xxz : f (x*(x*z)) = t
  yxz : f (y*(x*z)) = 0
  xzx : f (x*(z*x)) = u
  yzx : f (y*(z*x)) = 0


namespace SquareRules

variable (R : SquareRules x y z a b A B P Q)
include R

lemma yxy : y*(x*y) = 0 := by rw [move R.comm,R.sq,mul_zero]
lemma yyz : y*(y*z) = 0 := by rw [← mul_assoc,R.sq,zero_mul]

lemma zxx :
    b • (z*(x*x)) = A • (x*(z*y)) + B • (y*(z*y)) + P • (x*(x*y)) +
      z*(y*z) - a • (z*(y*x)) := by
  have he : z*(z*y) = z*z*y := (mul_assoc _ _ _).symm
  conv_lhs at he => rw [R.zy]
  conv_rhs at he => rw [R.zz]
  simp only [mul_add,mul_neg,mul_smul_comm,add_mul,smul_mul_assoc,mul_assoc,R.sq,
    mul_zero,smul_zero,add_zero] at he
  rw [← R.comm]
  calc
    _ = -(z*(y*z)) + a • (z*(x*y)) + b • (z*(x*x)) +
        z*(y*z) - a • (z*(x*y)) := by abel
    _ = _ := by rw [he]

lemma zxz :
    A • (z*(x*z)) = A • (x*(z*z)) + B • (y*(z*z)) +
      P • (x*(x*z)) + Q • (x*(y*z)) - B • (z*(y*z)) -
      P • (z*(x*x)) - Q • (z*(y*x)) := by
  have he : z*(z*z) = z*z*z := (mul_assoc _ _ _).symm
  conv_lhs at he => rw [R.zz]
  conv_rhs at he => rw [R.zz]
  simp only [mul_add,mul_smul_comm,add_mul,smul_mul_assoc,mul_assoc] at he
  rw [← R.comm]
  calc
    _ = A • (z*(x*z)) + B • (z*(y*z)) + P • (z*(x*x)) + Q • (z*(x*y)) -
        B • (z*(y*z)) - P • (z*(x*x)) - Q • (z*(x*y)) := by abel
    _ = _ := by rw [he]

end SquareRules

namespace Probe

variable (H : Probe f x y z s t u) (R : SquareRules x y z a b A B P Q)
include H R

lemma xxy : f (x*(x*y)) = 0 := by rw [R.comm,← move R.comm,H.yxx]
lemma xyz : f (x*(y*z)) = 0 := by rw [← move R.comm,H.yxz]

lemma xzy : f (x*(z*y)) = b*s := by
  rw [R.zy]
  simp only [mul_add,mul_neg,mul_smul_comm,map_add,map_neg,map_smul,smul_eq_mul,
    H.xyz R,H.xxy R,H.xxx,neg_zero,mul_zero,zero_add]

lemma yzy : f (y*(z*y)) = 0 := by
  rw [R.zy]
  simp only [mul_add,mul_neg,mul_smul_comm,map_add,map_smul,smul_eq_mul,
    R.yyz,map_zero,R.yxy,H.yxx,neg_zero,mul_zero,zero_add]

lemma zyx : f (z*(y*x)) = b*s := by
  rw [← mul_assoc,R.zy]
  simp only [add_mul,neg_mul,smul_mul_assoc,mul_assoc,map_add,map_neg,map_smul,smul_eq_mul,
    H.yzx,← move R.comm,H.yxx,H.xxx,neg_zero,mul_zero,zero_add]

lemma xzz : f (x*(z*z)) = A*t + P*s := by
  rw [R.zz]
  simp only [mul_add,mul_smul_comm,map_add,map_smul,smul_eq_mul,H.xxz,H.xyz R,H.xxx,
    H.xxy R,mul_zero,add_zero]

lemma yzz : f (y*(z*z)) = 0 := by
  rw [R.zz]
  simp only [mul_add,mul_smul_comm,map_add,map_smul,smul_eq_mul,H.yxz,R.yyz,map_zero,H.yxx,
    R.yxy,mul_zero,add_zero]

lemma zyz : f (z*(y*z)) = b*t := by
  rw [← mul_assoc,R.zy]
  simp only [add_mul,neg_mul,smul_mul_assoc,mul_assoc,map_add,map_neg,map_smul,smul_eq_mul,
    H.yzz R,H.xyz R,H.xxz,neg_zero,mul_zero,zero_add]

lemma zxx : f (z*(x*x)) = (A-a)*s + t := by
  have he := congrArg f R.zxx
  simp only [map_add,map_sub,map_smul,smul_eq_mul,H.xzy R,H.yzy R,H.xxy R,H.zyz R,
    H.zyx R] at he
  apply mul_left_cancel₀ R.nb
  linear_combination he

lemma zxz : f (z*(x*z)) = (P*a-Q*b)/A*s + (A-B*b/A)*t := by
  have he := congrArg f R.zxz
  simp only [map_add,map_sub,map_smul,smul_eq_mul,H.xzz R,H.yzz R,H.xxz,H.xyz R,
    H.zyz R,H.zxx R,H.zyx R] at he
  have ha := R.nA
  field_simp
  linear_combination he

end Probe


/-- Functional in length four vanishing on the three y-rows. -/
structure QProbe (f : E →ₗ[ℂ] ℂ) (x y z : E) (s t u : ℂ) : Prop where
  first : Probe (afterLeft f x) x y z s t u
  second : Probe (afterLeft f y) x y z 0 0 0

namespace QProbe

variable (H : QProbe f x y z s t u) (R : SquareRules x y z a b A B P Q)
include H R

lemma shiftX : Probe (afterRight f x) x y z s u ((A-a)*s+t) := by
  constructor
  · change f (x*(x*x)*x) = s
    rw [mul_assoc,mul_assoc]
    exact H.first.xxx
  · change f (y*(x*x)*x) = 0
    rw [mul_assoc,mul_assoc]
    exact H.second.xxx
  · change f (x*(x*z)*x) = u
    rw [mul_assoc,mul_assoc]
    exact H.first.xzx
  · change f (y*(x*z)*x) = 0
    rw [mul_assoc,mul_assoc]
    exact H.second.xzx
  · change f (x*(z*x)*x) = _
    rw [mul_assoc,mul_assoc]
    exact H.first.zxx R
  · change f (y*(z*x)*x) = 0
    rw [mul_assoc,mul_assoc]
    have ht := H.second.zxx R
    rw [mul_zero,add_zero] at ht
    exact ht

lemma shiftY : Probe (afterRight f y) x y z 0 (b*s) (b*s) := by
  constructor
  · change f (x*(x*x)*y) = 0
    rw [mul_assoc,mul_assoc]
    exact H.first.xxy R
  · change f (y*(x*x)*y) = 0
    rw [mul_assoc,mul_assoc]
    exact H.second.xxy R
  · change f (x*(x*z)*y) = _
    rw [mul_assoc,mul_assoc]
    exact H.first.xzy R
  · change f (y*(x*z)*y) = 0
    rw [mul_assoc,mul_assoc]
    exact (H.second.xzy R).trans (mul_zero _)
  · change f (x*(z*x)*y) = _
    rw [mul_assoc,mul_assoc,R.comm]
    exact H.first.zyx R
  · change f (y*(z*x)*y) = 0
    rw [mul_assoc,mul_assoc,R.comm]
    exact (H.second.zyx R).trans (mul_zero _)

lemma shiftZ : Probe (afterRight f z) x y z t (A*t+P*s)
    ((P*a-Q*b)/A*s + (A-B*b/A)*t) := by
  constructor
  · change f (x*(x*x)*z) = t
    rw [mul_assoc,mul_assoc]
    exact H.first.xxz
  · change f (y*(x*x)*z) = 0
    rw [mul_assoc,mul_assoc]
    exact H.second.xxz
  · change f (x*(x*z)*z) = _
    rw [mul_assoc,mul_assoc]
    exact H.first.xzz R
  · change f (y*(x*z)*z) = 0
    rw [mul_assoc,mul_assoc]
    have ht := H.second.xzz R
    rw [mul_zero,mul_zero,add_zero] at ht
    exact ht
  · change f (x*(z*x)*z) = _
    rw [mul_assoc,mul_assoc]
    exact H.first.zxz R
  · change f (y*(z*x)*z) = 0
    rw [mul_assoc,mul_assoc]
    have ht := H.second.zxz R
    rw [mul_zero,mul_zero,add_zero] at ht
    exact ht

lemma relation1 : -(B*b/A)*s + t - u = 0 := by
  have hy := (H.shiftY R).zxz R
  have hz := (H.shiftZ R).zyx R
  rw [← R.comm] at hz
  have hxy := (H.shiftY R).zxx R
  have hxx := (H.shiftX R).zxx R
  simp only [afterRight,LinearMap.coe_mk,AddHom.coe_mk,← mul_assoc] at hy hz hxy hxx
  have he := congrArg (fun q => f (z*x*q)) R.zy
  simp only [mul_add,mul_neg,mul_smul_comm,map_add,map_neg,map_smul,smul_eq_mul,
    ← mul_assoc,hy,hz,hxy,hxx] at he
  apply mul_left_cancel₀ R.nb
  linear_combination he

lemma relation2 :
    (-A*P+P*a-Q*b-B*P*b/A)*s + (-A^2+A*a-2*B*b+(P*a-Q*b)/A)*t - P*u = 0 := by
  have hzz := (H.shiftZ R).zxz R
  have hxz := (H.shiftZ R).zxx R
  have hyz := (H.shiftZ R).zyx R
  rw [← R.comm] at hyz
  have hxx := (H.shiftX R).zxx R
  have hxy := (H.shiftY R).zxx R
  simp only [afterRight,LinearMap.coe_mk,AddHom.coe_mk,← mul_assoc] at hzz hxz hyz hxx hxy
  have he := congrArg (fun q => f (z*x*q)) R.zz
  simp only [mul_add,mul_smul_comm,map_add,map_smul,smul_eq_mul,
    ← mul_assoc,hzz,hxz,hyz,hxx,hxy] at he
  have ha := R.nA
  field_simp at he ⊢
  linear_combination he

end QProbe
end
end QSkew
end PU2
