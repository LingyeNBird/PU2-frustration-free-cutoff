module

public import PU2.QutritRank3G9ProductRule

@[expose] public section


/-!
# The last binary dimension for a height-four product

In the coordinates of ProductRule the three degree-five words are
Y⁵, Y⁴X and Y³X². The quartic and its left and right multiples put all
three on a common line, even when the pure Y coefficient is zero.
-/
namespace PU2.QR3.G9
open QBranch QBoundary QFront QWord EdgeRank QSkew
open scoped BigOperators Matrix Pointwise
noncomputable section

variable {h : TwoQuditOp 3} {a b u v w x y z t : V} {m n : ℕ}

namespace ProductRule

variable {E : Type} [Ring E] [Algebra ℂ E] {X Y W Z : E}
    {c d e : ℂ} (R : ProductRule X Y W Z c d e)
include R

lemma append_y : (e+d) • Y ^ 5 = 0 := by
  have he := congrArg (· * Y) R.quartic
  have hh : X ^ 2 * Y = 0 := by rw [pow_two,mul_assoc,R.xy,mul_zero]
  rw [add_mul,smul_mul_assoc,smul_mul_assoc,sub_mul,mul_assoc,mul_assoc,hh,R.xy,
    mul_zero,mul_zero,sub_zero,smul_zero,zero_add,zero_mul,← pow_succ] at he
  exact he

lemma append_x : (e+d) • (Y ^ 4 * X) = (e-c) • (Y ^ 3 * X ^ 2) := by
  have he := congrArg (· * X) R.quartic
  rw [add_mul,smul_mul_assoc,smul_mul_assoc,sub_mul,mul_assoc,mul_assoc,← pow_succ,
    R.cube,mul_zero,zero_mul,zero_sub,smul_neg,← pow_two,neg_add_eq_zero] at he
  exact he.symm

lemma prepend_y : (e-c) • (Y ^ 3 * X ^ 2 - Y ^ 4 * X) = 0 := by
  have he := congrArg (Y * ·) R.quartic
  rw [mul_add,mul_smul_comm,mul_smul_comm,mul_sub,← mul_assoc,← mul_assoc,
    ← pow_succ',← pow_succ',← pow_succ',R.append_y,add_zero,mul_zero] at he
  exact he

lemma line : ∃ B : E, Y ^ 5 ∈ Submodule.span ℂ {B} ∧
    Y ^ 4 * X ∈ Submodule.span ℂ {B} ∧ Y ^ 3 * X ^ 2 ∈ Submodule.span ℂ {B} := by
  by_cases ht : e+d = 0
  · have hn : e-c ≠ 0 := by
      intro h
      apply R.off
      rw [← sub_eq_zero.mp h]
      exact ht
    have hx := R.append_x
    rw [ht,zero_smul] at hx
    have hz := (smul_eq_zero.mp hx.symm).resolve_left hn
    have hm := sub_eq_zero.mp ((smul_eq_zero.mp R.prepend_y).resolve_left hn)
    refine ⟨Y^5,Submodule.subset_span rfl,?_,?_⟩
    · rw [← hm,hz]
      exact Submodule.zero_mem _
    rw [hz]
    exact Submodule.zero_mem _
  refine ⟨Y ^ 3 * X ^ 2,?_,?_,Submodule.subset_span rfl⟩
  · rw [(smul_eq_zero.mp R.append_y).resolve_left ht]
    exact Submodule.zero_mem _
  apply (Submodule.smul_mem_iff _ ht).mp
  rw [R.append_x]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

end ProductRule

lemma S_fifth_form (D : Duo a x y) (P : Factor h x y) (hc : symb h x ^ 3 = 0)
    {B : Word h} (hb : B ∈ S h a 5) :
    ∃ r s t : ℂ, B = r • symb h y ^ 5 + s • (symb h y ^ 4 * symb h x) +
      t • (symb h y ^ 3 * symb h x ^ 2) := by
  have H := (product_extra D P 2).shift D.second hc
  obtain ⟨U,hU,rfl⟩ := H.next.next.onto _ hb
  obtain ⟨V,hV,rfl⟩ := H.next.onto _ hU
  obtain ⟨W,hW,rfl⟩ := H.onto _ hV
  obtain ⟨v,hv,t,rfl⟩ := rank_one_square D P hW
  obtain ⟨s,r,rfl⟩ := D.expand hv
  refine ⟨r,s,t,?_⟩
  simp only [map_add,map_smul,mul_add,mul_smul_comm,pow_succ,pow_zero,one_mul,mul_assoc]
  rw [add_comm (s • _)]

lemma S_line {B : Word h} (he : S h a n ≤ Submodule.span ℂ {B}) : size h a n ≤ 1 := by
  apply le_trans (Submodule.finrank_mono he)
  by_cases hb : B = 0
  · rw [hb,Submodule.span_singleton_eq_bot.mpr rfl,finrank_bot]
    exact Nat.zero_le _
  exact (finrank_span_singleton hb).le

lemma Aligned.fifth {C : Chain h a t 4} (A : Aligned C x y w) : size h a 5 ≤ 1 := by
  obtain ⟨_,_,_,_,R⟩ := A.presentation
  obtain ⟨B,h₁,h₂,h₃⟩ := R.line
  apply S_line (B := B)
  intro W hW
  obtain ⟨r,s,t,rfl⟩ := S_fifth_form A.duo A.factor R.cube hW
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ h₁)
    (Submodule.smul_mem _ _ h₂)) (Submodule.smul_mem _ _ h₃)

theorem Chain.product_four (C : Chain h a t 4) (D : Duo a x y) (P : Factor h x y)
    (F : Nine h) : ¬ IsFF1DOpenQ h 12 := by
  obtain ⟨_,_,A⟩ := C.align D P F
  exact C.five_one F rfl A.fifth

end
end PU2.QR3.G9
