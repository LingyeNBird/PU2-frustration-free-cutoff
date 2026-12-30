module

public import PU2.QutritRank3G10ExtraProdTerminal

@[expose] public section


/-!
# The additional-product cutoff

Reduce each of the first three blocks modulo suffixes of length
at least five. The common scalar obstruction forces the resulting
coefficient of XXX to be nonzero. The one initial Z allowed by ZZ
then gives the degree-ten binary test.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module QSkew
namespace Additional
variable {F : Type} [Ring F] [Algebra ℂ F] {X Y Z U W A B T J : F}
variable {S : Pair} {E : Axes z} {k l p q r s a b i j : ℂ}

omit [Algebra ℂ F] in
lemma Blocks.rightX (ha : Blocks X Z n A) : Blocks X Z n (A*X) := by
  have ht : Kill X Z (n+1) (A*X) := Kill.later ha (Nat.le_succ n)
  rw [Kill] at ht
  exact ht.1

lemma Blocks.replace (he : Blocks X Z n (X*Z-a • (X*X))) (hh : Blocks X Z n (A*(X*X))) :
    Blocks X Z n (A*(X*Z)) := by
  have ht := he.left A
  rw [mul_sub,mul_smul_comm] at ht
  simpa only [sub_add_cancel] using ht.add (hh.smul a)

namespace Form
variable (D : Form X Y Z k l p q r s)
variable (R : Regular k l p q r s a) (hp : p ≠ 0) (hr : p ≠ r)
include D R hp hr

lemma replace_u : Blocks X Z 4 (X*Z - a • (X*X)) := by
  apply Blocks.unscale (k := b₂ p q r s) _ R.nonzero
  have he : b₂ p q r s • (X*Z - a • (X*X)) = P X Z l p q r s := by
    unfold P
    rw [smul_sub,smul_smul,eq_neg_of_add_eq_zero_right R.eqn,neg_smul,sub_neg_eq_add,add_comm]
  rw [he]
  exact (D.block_bounds hp hr).1

lemma reduce_three : Blocks X Z 4 (X*X*X) := by
  have hu := D.replace_u R hp hr
  have h₁ := hu.left X
  have h₂ := hu.rightX
  have hh := ((D.block_bounds hp hr).2.later (by decide : 3 ≤ 4)).sub
    ((h₁.smul (a₂ k l p r s)).add (h₂.smul (a₃ k r s)))
  apply Blocks.unscale _ R.gap
  have he : (a₁ k l p s + (a₂ k l p r s + a₃ k r s)*a) • (X*X*X) =
      L X Z k l p r s - (a₂ k l p r s • (X*(X*Z - a • (X*X))) +
        a₃ k r s • ((X*Z - a • (X*X))*X)) := by
    simp only [L,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,← mul_assoc]
    module
  rw [he]
  exact hh

theorem ten : Dead X Z 10 1 := by
  have hu := D.replace_u R hp hr
  have ht := D.reduce_three R hp hr
  have hx : Blocks X Z 4 (X*X*(X*X)) := by
    rw [← mul_assoc]
    exact ht.rightX
  have h₂ : Blocks X Z 6 (X*X) :=
    Blocks.step D.zz (ht.later (by decide)) (hu.replace hx)
  have h₁ : Blocks X Z 7 X :=
    Blocks.step D.zz h₂ ((hu.replace (A := X) (by rw [← mul_assoc]; exact ht)).later (by decide))
  have h₀ : Blocks X Z 6 (X*Z) := by
    simpa only [one_mul] using (hu.later (by decide : 4 ≤ 6)).replace (A := 1)
      (by rw [one_mul]; exact h₂)
  apply Blocks.finish D.zz
  apply Blocks.step D.zz <;> rw [one_mul]
  · exact h₁
  exact h₀

end Form

theorem nonzero_case (P : ProdForm h z E S) (hp : P.p ≠ 0) (hs : P.s ≠ 0) :
    ¬ IsFF1DOpenQ h 14 := by
  obtain ⟨_,R⟩ := regular P hs
  exact branch_cutoff E P.table.sq.base (branch P) (no_two P hs)
    ((laws P).ten R hp P.p_ne_r) (by decide)

end Additional

theorem extra_product (A : Square h z) (he : Extra h z) : ¬ IsFF1DOpenQ h 14 := by
  obtain ⟨E,S,P⟩ := A.extra_normal he
  by_cases hs : P.s = 0
  · exact Additional.outer_zero P hs
  by_cases hp : P.p = 0
  · obtain ⟨Q,hq⟩ := Additional.turn P hp
    exact fun hf => Additional.outer_zero Q hq ((isFF1DOpenQ_revOp_iff h 14).mpr hf)
  exact Additional.nonzero_case P hp hs


end
end G10
end QR3
end PU2
