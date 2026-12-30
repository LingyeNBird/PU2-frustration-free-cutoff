module

public import PU2.QutritRank4SingularSquare

@[expose] public section


/-!
# The split case and the square overlap

Here xy = yx = 0 and zx = yz. The degree-four words x⁴ and y⁴ need
not vanish by the elementary mixed reductions alone. We instead keep
both contributions at the overlap of z³, including the y²z term.

Except at a specified parameter locus these identities kill x⁵, y⁵
and the two long transfers y⁴z and zy⁴ where appropriate. The exceptional
locus will be excluded by a two-dimensional representation.
-/

namespace PU2
namespace QSkew
noncomputable section

variable {E : Type*} [Ring E] [Algebra ℂ E] {x y z : E} {A B C P Q : ℂ}

def delta (A B C : ℂ) := A+C-B
def diff (A B C P Q : ℂ) := B*(C-A)+Q-P
def Nonexc (A B C P Q : ℂ) : Prop := B ≠ 0 ∨ A+C ≠ 0 ∨ P ≠ Q

namespace SplitRules
variable (R : SplitRules x y z A B C P Q)
include R

lemma xy_mul (w : E) : x*(y*w) = 0 := by rw [← mul_assoc,R.xy,zero_mul]
lemma yx_mul (w : E) : y*(x*w) = 0 := by rw [← mul_assoc,R.yx,zero_mul]
lemma zx_mul (w : E) : z*(x*w) = y*(z*w) := by rw [← mul_assoc,R.zx,mul_assoc]
lemma xzx : x*(z*x) = 0 := by rw [R.zx,R.xy_mul]
lemma yzy : y*(z*y) = 0 := by rw [← mul_assoc,← R.zx,mul_assoc,R.xy,mul_zero]
lemma xzx_mul (w : E) : x*(z*(x*w)) = 0 := by rw [R.zx_mul,R.xy_mul]
lemma yzy_mul (w : E) : y*(z*(y*w)) = 0 := by
  rw [← mul_assoc,← R.zx,mul_assoc,R.xy_mul,mul_zero]

lemma transport (i : ℕ) : z*x^i = y^i*z := by
  induction i with
  | zero => rw [pow_zero,pow_zero,mul_one,one_mul]
  | succ n ih => rw [pow_succ,← mul_assoc,ih,mul_assoc,R.zx,← mul_assoc,← pow_succ]

lemma zyz : z*(y*z) = B • (y*(y*z)) + P • (x*(x*x)) := by
  rw [← R.zx,← mul_assoc,R.zz]
  simp only [add_mul,smul_mul_assoc,mul_assoc,R.zx,R.xy_mul,R.yx,mul_zero,
    smul_zero,zero_add,add_zero]

lemma zxz : z*(x*z) = B • (y*(y*z)) + Q • (y*(y*y)) := by
  rw [R.zx_mul,R.zz]
  simp only [mul_add,mul_smul_comm,R.yx_mul,R.yzy,smul_zero,zero_add,add_zero]

lemma y2zz : y*(y*(z*z)) = B • (y*(y*(y*z))) + Q • (y*(y*(y*y))) := by
  rw [← R.zx_mul (z),R.zxz]
  simp only [mul_add,mul_smul_comm]

lemma zyyz : z*(y*(y*z)) = B • (y*(y*(y*z))) + P • (x*(x*(x*x))) := by
  have he := congrArg (· * x) R.zyz
  simp only [add_mul,smul_mul_assoc,mul_assoc,R.zx] at he
  exact he

lemma W : B • (y*(y*(y*z))) = 0 := by
  have he := congrArg (y * ·) R.zyz
  simp only [R.yzy_mul,mul_add,mul_smul_comm,R.yx_mul,smul_zero,add_zero] at he
  exact he.symm

lemma y2zz' : y*(y*(z*z)) = Q • (y*(y*(y*y))) := by rw [R.y2zz,R.W,zero_add]
lemma zyyz' : z*(y*(y*z)) = P • (x*(x*(x*x))) := by rw [R.zyyz,R.W,zero_add]

lemma zxx : z*(x*x) = y*(y*z) := by rw [R.zx_mul,R.zx]

lemma zzz_left :
    z*z*z = (P+A^2) • (x*(x*z)) + (A*C) • (x*(z*y)) +
      ((A+C)*P) • (x*(x*x)) + (B^2+C*B+Q) • (y*(y*z)) + (B*Q) • (y*(y*y)) := by
  conv_lhs => rw [R.zz]
  simp only [add_mul,smul_mul_assoc,mul_assoc]
  rw [R.zyz]
  rw [R.zz]
  simp only [mul_add,mul_smul_comm,R.xy_mul,R.yx_mul,R.yzy,smul_zero]
  module

lemma zzz_right :
    z*(z*z) = (Q+C^2) • (z*(y*y)) + (A*C) • (x*(z*y)) +
      (B*P) • (x*(x*x)) + (A*B+B^2+P) • (y*(y*z)) + ((A+C)*Q) • (y*(y*y)) := by
  conv_lhs => rw [R.zz]
  simp only [mul_add,mul_smul_comm]
  rw [R.zxz,R.zyz,R.zxx,← mul_assoc z z y,R.zz]
  simp only [add_mul,smul_mul_assoc,mul_assoc,R.yzy,R.xy,mul_zero,smul_zero]
  module

lemma overlap :
    (P+A^2) • (x*(x*z)) - (Q+C^2) • (z*(y*y)) +
      (delta A B C*P) • (x*(x*x)) - (delta A B C*Q) • (y*(y*y)) +
      diff A B C P Q • (y*(y*z)) = 0 := by
  have he := mul_assoc z z z
  rw [R.zzz_left,R.zzz_right] at he
  have hh := sub_eq_zero.mpr he
  symm
  rw [← hh]
  unfold delta diff
  module

lemma overlap_x :
    (delta A B C*P) • (x*(x*(x*x))) + diff A B C P Q • (y*(y*(y*z))) = 0 := by
  have he := congrArg (· * x) R.overlap
  simp only [add_mul,sub_mul,smul_mul_assoc,mul_assoc,R.zx,R.xy_mul,R.yx,mul_zero,
    zero_mul,smul_zero,sub_zero,zero_add] at he
  exact he

lemma overlap_y :
    -(delta A B C*Q) • (y*(y*(y*y))) + diff A B C P Q • (y*(y*(y*z))) = 0 := by
  have he := congrArg (y * ·) R.overlap
  simp only [mul_add,mul_sub,mul_smul_comm,R.yx_mul,R.yzy_mul,smul_zero,
    mul_zero,sub_zero,zero_add,zero_sub] at he
  rw [neg_smul]
  exact he

lemma transfer_dichotomy (hne : Nonexc A B C P Q) :
    y*(y*(y*z)) = 0 ∨ delta A B C ≠ 0 := by
  by_cases h₀ : delta A B C = 0
  · left
    by_contra hw
    have hb := (smul_eq_zero.mp R.W).resolve_right hw
    have he := R.overlap_x
    rw [h₀,zero_mul,zero_smul,zero_add] at he
    have hh := (smul_eq_zero.mp he).resolve_right hw
    simp only [diff,hb,zero_mul,zero_add,sub_eq_zero] at hh
    simp only [delta,hb,sub_zero] at h₀
    exact hne.elim (fun h => h hb) (fun h => h.elim (fun h => h h₀) (fun h => h hh.symm))
  exact Or.inr h₀

lemma fifth_no_transfer (hw : y*(y*(y*z)) = 0) :
    x*(x*(x*(x*x))) = 0 ∧ y*(y*(y*(y*y))) = 0 := by
  have he : z*(y*(y*(y*z))) = z*(y*(y*z))*x := by simp only [mul_assoc,R.zx]
  have hf : y*(y*(y*(z*z))) = y*(y*(y*z))*z := by simp only [mul_assoc]
  rw [hw,mul_zero,R.zyyz',smul_mul_assoc,mul_assoc,mul_assoc,mul_assoc] at he
  rw [R.y2zz',mul_smul_comm,hw,zero_mul] at hf
  exact ⟨(smul_eq_zero.mp he.symm).resolve_left R.nP,
    (smul_eq_zero.mp hf).resolve_left R.nQ⟩

lemma fifth_delta (ht : delta A B C ≠ 0) :
    x*(x*(x*(x*x))) = 0 ∧ y*(y*(y*(y*y))) = 0 := by
  have hx := congrArg (x * ·) R.overlap_x
  have hy := congrArg (· * y) R.overlap_y
  simp only [mul_add,mul_smul_comm,R.xy_mul,smul_zero,add_zero,mul_zero] at hx
  simp only [add_mul,smul_mul_assoc,mul_assoc,R.yzy,zero_mul,smul_zero,add_zero,
    mul_zero] at hy
  exact ⟨(smul_eq_zero.mp hx).resolve_left (mul_ne_zero ht R.nP),
    (smul_eq_zero.mp hy).resolve_left (neg_ne_zero.mpr (mul_ne_zero ht R.nQ))⟩

lemma fifth (hne : Nonexc A B C P Q) :
    x*(x*(x*(x*x))) = 0 ∧ y*(y*(y*(y*y))) = 0 :=
  (R.transfer_dichotomy hne).elim R.fifth_no_transfer R.fifth_delta

lemma zW (hne : Nonexc A B C P Q) : z*(y*(y*(y*z))) = 0 := by
  have he : z*(y*(y*(y*z))) = z*(y*(y*z))*x := by simp only [mul_assoc,R.zx]
  rw [he,R.zyyz',smul_mul_assoc,mul_assoc,mul_assoc,mul_assoc,(R.fifth hne).1,smul_zero]

lemma Wz (hne : Nonexc A B C P Q) : y*(y*(y*z))*z = 0 := by
  rw [mul_assoc,mul_assoc,mul_assoc,R.y2zz',mul_smul_comm,(R.fifth hne).2,smul_zero]

lemma y4z (hne : Nonexc A B C P Q) : y*(y*(y*(y*z))) = 0 := by
  rcases R.transfer_dichotomy hne with hw | ht
  · rw [hw,mul_zero]
  · have he := congrArg (z * ·) R.overlap_x
    simp only [mul_add,mul_smul_comm,R.zW hne,smul_zero,add_zero,mul_zero,
      R.zx_mul,R.zx] at he
    exact (smul_eq_zero.mp he).resolve_left (mul_ne_zero ht R.nP)


/-- A second overlap relates the two long mixed words. -/
lemma bridge : P • (x*(x*(x*z))) + (B*Q) • (y*(y*(y*y))) =
    Q • (z*(y*(y*y))) + (B*P) • (x*(x*(x*x))) := by
  have he : z*(y*z)*z = z*(y*(z*z)) := by simp only [mul_assoc]
  rw [R.zyz] at he
  conv_rhs at he => rw [R.zz]
  simp only [add_mul,mul_add,mul_smul_comm,smul_mul_assoc,mul_assoc,R.y2zz',
    R.yx_mul,R.yzy,R.zyyz',smul_zero,zero_add,add_zero,smul_smul] at he
  rw [add_comm,add_comm (Q • _)]
  exact he

lemma first_tail (hne : Nonexc A B C P Q) :
    P • (x*(x*(x*(x*z)))) = Q • (x*(z*(y*(y*y)))) := by
  have he := congrArg (x * ·) R.bridge
  simp only [mul_add,mul_smul_comm,R.xy_mul,(R.fifth hne).1,smul_zero,add_zero] at he
  exact he

lemma last_tail (hne : Nonexc A B C P Q) :
    P • (x*(x*(x*(z*y)))) = Q • (z*(y*(y*(y*y)))) := by
  have he := congrArg (· * y) R.bridge
  simp only [add_mul,smul_mul_assoc,mul_assoc,R.xy,(R.fifth hne).2,smul_zero,
    mul_zero,add_zero] at he
  exact he

lemma x5z (hne : Nonexc A B C P Q) : x*(x*(x*(x*(x*z)))) = 0 := by
  have he := congrArg (· * z) (R.fifth hne).1
  simp only [mul_assoc,zero_mul] at he
  exact he

lemma x2zy3 (hne : Nonexc A B C P Q) : x*(x*(z*(y*(y*y)))) = 0 := by
  have he := congrArg (x * ·) (R.first_tail hne)
  rw [mul_smul_comm,mul_smul_comm,R.x5z hne,smul_zero] at he
  exact (smul_eq_zero.mp he.symm).resolve_left R.nQ

lemma x3zy2 (hne : Nonexc A B C P Q) : x*(x*(x*(z*(y*y)))) = 0 := by
  have he := congrArg (· * y) (R.last_tail hne)
  simp only [smul_mul_assoc,mul_assoc,(R.fifth hne).2,mul_zero,smul_zero] at he
  exact (smul_eq_zero.mp he).resolve_left R.nP

lemma next_bridge (hne : Nonexc A B C P Q) :
    P • (x*(x*(x*(x*(z*y))))) = Q • (x*(z*(y*(y*(y*y))))) := by
  have he := congrArg (x * ·) (R.last_tail hne)
  rw [mul_smul_comm,mul_smul_comm] at he
  exact he

lemma split_tail_A (hne : Nonexc A B C P Q) :
    A • (x*(z*(y*(y*(y*y))))) = 0 := by
  have hx : z*(x*(x*(x*(z*y)))) = 0 := by
    rw [R.zx_mul,R.zx_mul,R.zx_mul,← mul_assoc z z y,R.zz]
    simp only [add_mul,smul_mul_assoc,mul_assoc,mul_add,mul_smul_comm,
      R.yx_mul,R.yzy,R.yzy_mul,(R.fifth hne).2,mul_zero,smul_zero,add_zero,zero_add]
  have hz : z*(z*(y*(y*(y*y)))) = A • (x*(z*(y*(y*(y*y))))) := by
    rw [← mul_assoc z z,R.zz]
    simp only [add_mul,smul_mul_assoc,mul_assoc,R.yzy_mul,R.xy_mul,(R.fifth hne).2,
      mul_zero,smul_zero,add_zero]
  have he := congrArg (fun t => z*(t*y)) R.bridge
  simp only [add_mul,smul_mul_assoc,mul_assoc,mul_smul_comm,hx,hz,
    R.xy,(R.fifth hne).2,mul_zero,smul_zero,add_zero] at he
  exact (smul_eq_zero.mp he.symm).resolve_left R.nQ

lemma split_tail_U (hne : Nonexc A B C P Q) :
    (P+A^2) • (x*(x*(x*(x*(z*y))))) = 0 := by
  have he := congrArg (fun t => x*(x*(t*y))) R.overlap
  simp only [add_mul,sub_mul,smul_mul_assoc,mul_assoc,mul_add,mul_sub,mul_smul_comm,
    R.x2zy3 hne,R.xy,R.xy_mul,mul_zero,zero_mul,smul_zero,sub_zero,add_zero] at he
  exact he

lemma extreme (hne : Nonexc A B C P Q) :
    x*(x*(x*(x*(z*y)))) = 0 ∧ x*(z*(y*(y*(y*y)))) = 0 := by
  have he := R.next_bridge hne
  by_cases ha : A = 0
  · have hh := R.split_tail_U hne
    rw [ha,zero_pow (by decide),add_zero] at hh
    rw [hh] at he
    exact ⟨(smul_eq_zero.mp hh).resolve_left R.nP,(smul_eq_zero.mp he.symm).resolve_left R.nQ⟩
  · have hh := (smul_eq_zero.mp (R.split_tail_A hne)).resolve_left ha
    rw [hh,smul_zero] at he
    exact ⟨(smul_eq_zero.mp he).resolve_left R.nP,hh⟩

end SplitRules
end
end QSkew
end PU2
