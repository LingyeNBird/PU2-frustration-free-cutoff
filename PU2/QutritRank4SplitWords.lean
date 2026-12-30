module

public import PU2.QutritRank4SplitOverlap

@[expose] public section


/-!
# Reduction of all split words

The list consists of xⁿ, yⁿ, yⁿ⁻¹z and xⁱzyʲ. Test the list on an
arbitrary right argument W. The same test one degree shorter holds
on xW, yW and zW. The identity z yʲ z = z² xʲ handles an arbitrary
internal block, so the induction does not depend on any rewrite strategy.
-/

namespace PU2
namespace QSkew
noncomputable section

variable {E : Type*} [Ring E] {x y z W : E} {n : ℕ}

/-- Vanishing of the split normal words with a common suffix. -/
structure Ends (x y z : E) (n : ℕ) (W : E) : Prop where
  first : x^n*W = 0
  last : y^n*W = 0
  mid : ∀ i : ℕ, i+1 = n → y^i*(z*W) = 0
  mixed : ∀ i j : ℕ, i+j+1 = n → x^i*(z*(y^j*W)) = 0

lemma Ends.front (H : Ends x y z (n+1) W) : x^n*(z*W) = 0 := by
  simpa only [pow_zero,one_mul] using H.mixed n 0 rfl

lemma Ends.back (H : Ends x y z (n+1) W) : z*(y^n*W) = 0 := by
  simpa only [pow_zero,one_mul] using H.mixed 0 n (by omega)

lemma Ends.start (H : Ends x y z (n+1) W) : y^n*(z*W) = 0 := H.mid n rfl

variable [Algebra ℂ E] {A B C P Q : ℂ}
namespace SplitRules
variable (R : SplitRules x y z A B C P Q)
include R

lemma px (n : ℕ) : x^(n+1)*y = 0 := by rw [pow_succ,mul_assoc,R.xy,mul_zero]
lemma py (n : ℕ) : y^(n+1)*x = 0 := by rw [pow_succ,mul_assoc,R.yx,mul_zero]

lemma x_right (H : Ends x y z (n+1) W) : Ends x y z n (x*W) := by
  constructor
  · rw [← mul_assoc,← pow_succ,H.first]
  · cases n with
    | zero => simpa only [Nat.reduceAdd,pow_zero,one_mul,pow_one] using H.first
    | succ n => rw [← mul_assoc,R.py,zero_mul]
  · intro i hi
    subst n
    rw [R.zx_mul,← mul_assoc,← pow_succ,H.start]
  · intro i j he
    cases j with
    | succ j => rw [← mul_assoc (y^(j+1)),R.py,zero_mul,mul_zero,mul_zero]
    | zero =>
      rw [pow_zero,one_mul,R.zx_mul]
      cases i with
      | succ i => rw [← mul_assoc,R.px,zero_mul]
      | zero =>
        subst n
        rw [pow_zero,one_mul]
        simpa only [pow_one] using H.start

lemma y_right (H : Ends x y z (n+1) W) : Ends x y z n (y*W) := by
  constructor
  · cases n with
    | zero => simpa only [Nat.reduceAdd,pow_zero,one_mul,pow_one] using H.last
    | succ n => rw [← mul_assoc,R.px,zero_mul]
  · rw [← mul_assoc,← pow_succ,H.last]
  · intro i hi
    cases i with
    | zero =>
      subst n
      simpa only [pow_zero,one_mul,pow_one] using H.back
    | succ i => rw [pow_succ,mul_assoc,R.yzy_mul,mul_zero]
  · intro i j he
    rw [← mul_assoc (y^j),← pow_succ]
    exact H.mixed _ _ (by omega)

lemma z_two (H : Ends x y z 2 W) : z*(z*W) = 0 := by
  have h₁ := H.front
  have h₂ := H.start
  have h₃ := H.back
  have h₄ := H.first
  have h₅ := H.last
  simp only [pow_one,sq,mul_assoc] at h₁ h₂ h₃ h₄ h₅
  rw [← mul_assoc,R.zz]
  simp only [add_mul,smul_mul_assoc,mul_assoc,h₁,h₂,h₃,h₄,h₅,smul_zero,zero_add]

lemma yzz (H : Ends x y z (n+2) W) : y^n*(z*(z*W)) = 0 := by
  cases n with
  | zero => rw [pow_zero,one_mul]; exact R.z_two H
  | succ n =>
    have h₁ := H.start
    have h₂ := H.last
    rw [pow_succ,mul_assoc] at h₁
    rw [pow_succ,mul_assoc,pow_succ,mul_assoc] at h₂
    rw [← mul_assoc z z,R.zz]
    simp only [add_mul,smul_mul_assoc,mul_add,mul_smul_comm,mul_assoc]
    have hx (u : E) : y^(n+1)*(x*u) = 0 := by rw [← mul_assoc,R.py,zero_mul]
    have hzy : y^(n+1)*(z*(y*W)) = 0 := by rw [pow_succ,mul_assoc,R.yzy_mul,mul_zero]
    rw [hx,h₁,hzy,hx,h₂]
    simp

lemma xzz (H : Ends x y z (n+2) W) : x^n*(z*(z*W)) = 0 := by
  cases n with
  | zero => rw [pow_zero,one_mul]; exact R.z_two H
  | succ n =>
    have h₁ := H.front
    have h₂ := H.first
    have h₃ := H.mixed (n+1) 1 rfl
    rw [pow_one] at h₃
    rw [pow_succ,mul_assoc] at h₁
    rw [pow_succ,mul_assoc,pow_succ,mul_assoc] at h₂
    rw [← mul_assoc z z,R.zz]
    simp only [add_mul,smul_mul_assoc,mul_add,mul_smul_comm,mul_assoc]
    have hy (u : E) : x^(n+1)*(y*u) = 0 := by rw [← mul_assoc,R.px,zero_mul]
    rw [h₁,hy,h₃,h₂,hy]
    simp

lemma sandwich (j : ℕ) :
    z*(y^(j+1)*z) = B • (y^(j+2)*z) + P • x^(j+3) := by
  rw [← R.transport,← mul_assoc z z,pow_succ',← mul_assoc (z*z),mul_assoc z z x,
    R.zx,R.zyz,add_mul,smul_mul_assoc,smul_mul_assoc]
  have h₁ : y*(y*z)*x^j = y^(j+2)*z := by
    rw [mul_assoc,mul_assoc,R.transport,pow_succ',pow_succ',mul_assoc,mul_assoc]
  have h₂ : x*(x*x)*x^j = x^(j+3) := by
    rw [pow_succ',pow_succ',pow_succ',mul_assoc,mul_assoc]
  rw [h₁,h₂]

lemma z_right (H : Ends x y z (n+1) W) : Ends x y z n (z*W) := by
  refine ⟨H.front,H.start,?_,?_⟩
  · intro i hi
    subst n
    exact R.yzz H
  · intro i j he
    cases j with
    | zero =>
      subst n
      rw [pow_zero,one_mul]
      exact R.xzz H
    | succ j =>
      rw [← mul_assoc (y^(j+1)),← mul_assoc z,R.sandwich,add_mul,smul_mul_assoc,
        smul_mul_assoc,mul_add,mul_smul_comm,mul_smul_comm,← mul_assoc (x^i) (x^(j+3)),
        ← pow_add,show i+(j+3)=n+1 by omega,H.first,smul_zero,add_zero]
      cases i with
      | zero =>
        rw [pow_zero,one_mul]
        rw [mul_assoc]
        exact (congrArg (B • ·) (H.mid (j+2) (by omega))).trans (smul_zero B)
      | succ i =>
        rw [pow_succ' y,mul_assoc,mul_assoc,← mul_assoc (x^(i+1)),R.px,zero_mul,smul_zero]

lemma exhaust (H : Ends x y z n W) : Exhaust x y z n W := by
  induction n generalizing W with
  | zero =>
    have he := H.first
    rwa [pow_zero,one_mul] at he
  | succ n ih =>
    rw [Exhaust]
    exact ⟨ih (R.x_right H),ih (R.y_right H),ih (R.z_right H)⟩

theorem death (hne : Nonexc A B C P Q) : Exhaust x y z 6 1 := by
  apply R.exhaust
  constructor
  · rw [mul_one,pow_succ',show x^5 = 0 from by
      simpa only [pow_succ',pow_zero,one_mul,mul_one] using (R.fifth hne).1,mul_zero]
  · rw [mul_one,pow_succ',show y^5 = 0 from by
      simpa only [pow_succ',pow_zero,one_mul,mul_one] using (R.fifth hne).2,mul_zero]
  · intro i he
    have hi : i = 5 := by omega
    subst i
    simp only [mul_one,pow_succ',pow_zero,mul_assoc,R.y4z hne,mul_zero]
  · intro i j he
    have hi : i ≤ 5 := by omega
    have hj : j = 5-i := by omega
    subst j
    interval_cases i
    all_goals simp only [Nat.reduceSub,pow_succ',pow_zero,mul_one,mul_assoc,
      (R.fifth hne).2,R.x5z hne,R.x2zy3 hne,R.x3zy2 hne,(R.extreme hne).1,
      (R.extreme hne).2,mul_zero]


end SplitRules

open QBranch QBoundary QWord
open scoped Matrix

def splitX : Mat := !![1,0;0,0]
def splitY (s : ℂ) : Mat := !![0,0;0,s]
def splitZ (a k P : ℂ) : Mat := !![a,1;P,-k]

variable {l m : Lin} {p q : Quad} {s k : ℂ} {h : TwoQuditOp 3} {e : Frame}

set_option maxHeartbeats 1200000 in
lemma split_model (hl : l.a = 0) (hs : l.b*s = 1) (hk : k = p.c*s^2)
    (hA : m.a = p.a-k) (hB : m.b*s = p.a-k)
    (hP : P = m.a*p.a+q.a-p.a^2) (hQ : P = q.c*s^2-(m.b*s)*k-k^2) :
    Model splitX (splitY s) (splitZ p.a k P) xy l m p q := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [splitX,splitY,Matrix.mul_apply,Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [splitX,splitY,xy,Quad.val]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [splitX,splitY,splitZ,Lin.val,Quad.val,Matrix.mul_apply,Fin.sum_univ_two,hl,hs]
    linear_combination hk
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [splitX,splitY,splitZ,Lin.val,Quad.val,Matrix.mul_apply,Fin.sum_univ_two]
    · linear_combination hP
    · linear_combination -hA
    · linear_combination -P*hB
    · linear_combination hQ

lemma Table.split_nonexc (D : Table h e xy l m p q) (hl : l.a = 0) (hb : l.b ≠ 0) :
    Nonexc (m.a-p.a) (m.b/l.b+p.c/l.b^2-p.a) (p.c/l.b^2)
      (m.a*p.a+q.a-p.a^2) (q.c/l.b^2 - (m.b/l.b)*(p.c/l.b^2) - (p.c/l.b^2)^2) := by
  by_contra he
  simp only [Nonexc,ne_eq,not_or,not_not] at he
  obtain ⟨hB,hA,hQ⟩ := he
  let s := l.b⁻¹
  let k := p.c/l.b^2
  have hs : l.b*s = 1 := mul_inv_cancel₀ hb
  have hk : k = p.c*s^2 := by unfold s k; rw [inv_pow,div_eq_mul_inv]
  have h₁ : m.a = p.a-k := by unfold k; linear_combination hA
  have h₂ : m.b*s = p.a-k := by
    change m.b/l.b = p.a-p.c/l.b^2
    linear_combination hB
  have h₃ : m.a*p.a+q.a-p.a^2 = q.c*s^2-(m.b*s)*k-k^2 := by
    unfold s k
    rw [inv_pow]
    exact hQ
  exact D.forbid_x (split_model hl hs hk h₁ h₂ rfl h₃) rfl rfl

theorem no_split : ¬ SplitCase := by
  rintro ⟨h,e,l,m,p,q,D,hl,hb⟩
  obtain ⟨hxy,hyx,hzx,hzz⟩ := D.model.split_scaled hl hb
  obtain ⟨hp,hq⟩ := D.split_coeffs hl hb
  have R := split_change (a := p.a) (k := p.c/l.b^2) (A := m.a) (B := m.b/l.b)
    (P := q.a) (Q := q.c/l.b^2) hxy hyx hzx hzz hp hq
  have hd := R.death (D.split_nonexc hl hb)
  exact no_live_words (e := e) (hd.unshift.unsmuly hb) D.bad.live

/-- Only the monic case remains. -/
theorem Bad.regular (D : Bad h e) : RegularCase :=
  D.normal.elim id (fun he => (he.elim no_split no_singular).elim)

end
end QSkew
end PU2
