module

public import PU2.QutritRank3G10ExtraProdZero

@[expose] public section


/-!
# A two-dimensional right module for the exceptional block equations

Recall that T stands for X and U for XZ. Evaluate every block
except the last at the two scalars i and j. The two basis states
record a final T or U. Right multiplication is given by three
explicit two by two matrices, whose last relation has the two
scalar block equations in its second row after clearing s².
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

def b₁ (l p q s : ℂ) := l*p*p-q*s
def b₂ (p q r s : ℂ) := s*s*p-q*s*r
def a₁ (k l p s : ℂ) := l*p-k*s
def a₂ (k l p r s : ℂ) := l*p*r-k*s*p
def a₃ (k r s : ℂ) := s*s-k*s*r
def common (k l p q r s i j : ℂ) : Prop :=
  a₁ k l p s*i^3 + (a₂ k l p r s+a₃ k r s)*i*j = 0 ∧
  b₁ l p q s*i^2 + b₂ p q r s*j = 0

structure Regular (k l p q r s a : ℂ) : Prop where
  nonzero : b₂ p q r s ≠ 0
  eqn : b₁ l p q s + b₂ p q r s*a = 0
  gap : a₁ k l p s + (a₂ k l p r s+a₃ k r s)*a ≠ 0

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
def actX (i j : ℂ) : Mat := !![i,0;j,0]
def actY (a b : ℂ) : Mat := !![0,0;a,b]
def actZ : Mat := !![0,1;0,0]

lemma scalar_rows (hs : s ≠ 0) (hc : common k l p q r s i j)
    (ha : s*a = -(i^2+r*j)) (hb : s*b = -(p*i)) :
    j*i + k*(a*i+b*j) + l*(b*a) = 0 ∧ p*j+l*(b*b)+q*a = 0 := by
  obtain ⟨h₁,h₂⟩ := hc
  unfold a₁ a₂ a₃ at h₁
  unfold b₁ b₂ at h₂
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero hs hs)
    linear_combination h₁ + (s*k*i-l*p*i) * ha + (s*k*j+l*s*a) * hb
  apply mul_left_cancel₀ (mul_ne_zero hs hs)
  linear_combination h₂ + s*q * ha + l*(s*b-p*i) * hb

lemma realization (hs : s ≠ 0) (hc : common k l p q r s i j) :
    ∃ Y : Mat, Form (actX i j) Y actZ k l p q r s := by
  let a := -(i^2+r*j)/s
  let b := -(p*i)/s
  have ha : s*a = -(i^2+r*j) := mul_div_cancel₀ _ hs
  have hb : s*b = -(p*i) := mul_div_cancel₀ _ hs
  obtain ⟨hh,hk⟩ := scalar_rows hs hc ha hb
  refine ⟨actY a b,?_,?_,?_⟩
  · ext u v
    fin_cases u <;> fin_cases v <;> simp [actX,actY,Matrix.mul_apply,Fin.sum_univ_two]
  · ext u v
    fin_cases u <;> fin_cases v <;> simp [actZ,Matrix.mul_apply,Fin.sum_univ_two]
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp [form,actX,actY,actZ]
  · linear_combination ha
  · linear_combination hb
  · linear_combination hh
  linear_combination hk

lemma survives {f : V →ₗ[ℂ] Mat} (H : ProductOK h f) {x : V} (hx : f x ≠ 0)
    (he : f x * f x = f x) : ∀ n, IsFF1DOpenQ h n := by
  intro n
  have hn : f x ^ n ≠ 0 := by
    intro hh
    have ht : f x^n * f x = f x := by
      clear hh
      induction n with
      | zero => rw [pow_zero,one_mul]
      | succ n ih => rw [pow_succ',mul_assoc,ih,he]
    rw [hh,zero_mul] at ht
    exact hx ht.symm
  obtain ⟨φ,hφ⟩ := unit_dual hn
  exact ⟨_,fun hh => one_ne_zero (hφ.symm.trans (state_zero φ x hh)),H.ground φ n⟩

lemma trial (P : ProdForm h z E S) (hs : P.s ≠ 0) (hc : common P.k P.l P.p P.q P.r P.s i j) :
    ∃ f : V →ₗ[ℂ] Mat, ProductOK h f ∧ f E.x = actX i j ∧ f z = actZ := by
  obtain ⟨Y,hy⟩ := realization hs hc
  let f := assign E.forms (actX i j) Y actZ
  have hx : f E.x = actX i j := assign_a _ _ _ _
  have hy' : f E.y = Y := assign_b _ _ _ _
  have hz : f z = actZ := assign_c _ _ _ _
  refine ⟨f,model P ?_,hx,hz⟩
  rw [hx,hy',hz]
  exact hy

theorem regular (P : ProdForm h z E S) (hs : P.s ≠ 0) :
    ∃ a, Regular P.k P.l P.p P.q P.r P.s a := by
  have hn : b₂ P.p P.q P.r P.s ≠ 0 := by
    intro he
    obtain ⟨f,hf,hx,hz⟩ := trial P hs (i := 0) (j := 1) (by simp [common,he])
    have hu : f (E.x+z) * f (E.x+z) = 1 := by
      rw [map_add,hx,hz]
      ext u v
      fin_cases u <;> fin_cases v <;> simp [actX,actZ,Matrix.mul_apply,Fin.sum_univ_two]
    exact unit_impossible P.table.sq.base hf (x := E.x+z) ⟨⟨_,_,hu,hu⟩,rfl⟩
  let a := -b₁ P.l P.p P.q P.s / b₂ P.p P.q P.r P.s
  have he : b₁ P.l P.p P.q P.s + b₂ P.p P.q P.r P.s*a = 0 := by
    rw [show b₂ P.p P.q P.r P.s*a = -b₁ P.l P.p P.q P.s from mul_div_cancel₀ _ hn,add_neg_cancel]
  refine ⟨a,hn,he,?_⟩
  intro hg
  obtain ⟨f,hf,hx,_⟩ := trial P hs (i := 1) (j := a) (by simp [common,he,hg])
  apply P.table.sq.base.finite
  apply survives (x := E.x) hf
  · rw [hx]
    exact fun he => one_ne_zero (congrFun (congrFun he 0) 0 : (1 : ℂ) = 0)
  rw [hx]
  ext u v
  fin_cases u <;> fin_cases v <;> simp [actX,Matrix.mul_apply,Fin.sum_univ_two]

end Additional


end
end G10
end QR3
end PU2
