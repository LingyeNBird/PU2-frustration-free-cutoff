module

public import PU2.QutritRank3G10BinaryCutDrop
public import PU2.QutritRank3G10BinaryCutParameters

@[expose] public section


/-!
# The binary cubic and the invertible-letter obstruction

Use a, b, e for the coefficients A, D₀, C of (52). An invertible
first generator in any finite-dimensional realization of that cubic
would recover the third generator, hence realize the original three
relations with a nonnilpotent letter.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module QSkew Graded
variable {F : Type} [Ring F] [Algebra ℂ F] {X Y Z : F}
variable {E : Axes z} {a b c d e p q r : ℂ}


abbrev BOne (h : TwoQuditOp 3) (z : V) (E : Axes z) (d c a b e : ℂ) :=
  Outer h z E d 1 c (d*d+c*a) (d+c*b) (c*(e+d))

lemma to_bone (D : Outer h z E d 1 c p q r) :
    ∃ a b e, BOne h z E d c a b e ∧ p = d*d+c*a ∧ q = d+c*b ∧ r = c*(e+d) := by
  have hc := D.c_ne
  have hp : p = d*d+c*((p-d*d)/c) := by field_simp; ring
  have hq : q = d+c*((q-d)/c) := by field_simp; ring
  have hr : r = c*(r/c-d+d) := by field_simp; ring
  exact ⟨_,_,_,by unfold BOne; rwa [← hp,← hq,← hr],hp,hq,hr⟩

lemma unit_impossible [FiniteDimensional ℂ F] [Nontrivial F] (A : FinCase h)
    {f : V →ₗ[ℂ] F} (H : ProductOK h f) (hx : IsUnit (f x)) : False := by
  apply A.finite
  intro n
  obtain ⟨φ,hφ⟩ := unit_dual (hx.pow n).ne_zero
  exact ⟨_,fun he => one_ne_zero (hφ.symm.trans (state_zero φ x he)),H.ground φ n⟩

def upper (X Z : F) (d c : ℂ) := d • X + c • Z

def term (X Z : F) (d c a b e : ℂ) := quad X Z (d*d+c*a) (d+c*b) (c*(e+d))

lemma cubic_identity (X Z : F) (d c a b e : ℂ) (hz : Z*Z = 0) :
    upper X Z d c * (upper X Z d c * X) + upper X Z d c * X * Z -
      X * term X Z d c a b e =
    c • (Z*X*Z - (a • (X*X*X) + b • (X*X*Z) + e • (X*Z*X) - d • (Z*X*X))) := by
  simp only [upper,term,quad,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
    ← mul_assoc,hz,zero_mul,smul_zero]
  module

lemma first_identity (X Y Z : F) (d c : ℂ) :
    X*Y = quad X Z d 1 c ↔ X*(Y-Z) = upper X Z d c * X := by
  rw [quad,one_smul,mul_sub,sub_eq_iff_eq_add,upper,add_mul,smul_mul_assoc,smul_mul_assoc,
    add_right_comm (d • (X*X))]

lemma multiply_rule (h₁ : X*(Y-Z) = upper X Z d c * X) :
    X*((Y-Z)*Y) = upper X Z d c * (upper X Z d c * X) + upper X Z d c * X * Z := by
  rw [← mul_assoc,h₁,mul_assoc (upper _ _ _ _) X Y]
  rw [mul_sub] at h₁
  rw [sub_eq_iff_eq_add.mp h₁,mul_add,← mul_assoc (upper _ _ _ _) X Z]

lemma BOne.a_ne (D : BOne h z E d c a b e) : a ≠ 0 := by
  intro h₀
  exact D.gap (by rw [h₀,mul_zero,add_zero])

lemma reduce_cubic (hc : c ≠ 0) (hz : Z*Z = 0) (h₁ : X*Y = quad X Z d 1 c)
    (h₂ : (Y-Z)*Y = term X Z d c a b e) : Cubic X Z a b e d := by
  refine ⟨hz,?_⟩
  have hh := cubic_identity X Z d c a b e hz
  rw [← multiply_rule ((first_identity _ _ _ _ _).mp h₁),h₂,sub_self,eq_comm,smul_eq_zero] at hh
  exact sub_eq_zero.mp (hh.resolve_left hc)

lemma BOne.cubic (D : BOne h z E d c a b e) : Cubic (gen h E.x) (gen h z) a b e d :=
  reduce_cubic D.c_ne D.equations.1 D.equations.2.1 D.equations.2.2


lemma recover (H : Cubic X Z a b e d) (hx : IsUnit X) (c : ℂ) :
    ∃ Y, X*Y = quad X Z d 1 c ∧ (Y-Z)*Y = term X Z d c a b e := by
  obtain ⟨x,rfl⟩ := hx
  let U := upper (x : F) Z d c
  let Y := x.inv * (U*x) + Z
  have he : (x : F) * (Y-Z) = U*x := by
    unfold Y
    rw [add_sub_cancel_right,← mul_assoc,x.val_inv,one_mul]
  refine ⟨Y,(first_identity _ _ _ _ _).mpr he,?_⟩
  have hh := cubic_identity (x : F) Z d c a b e H.zz
  rw [← multiply_rule he,H.zxz,sub_self,smul_zero,sub_eq_zero] at hh
  have ht := congrArg (fun w => x.inv * w) hh
  simpa only [← mul_assoc,x.inv_val,one_mul] using ht

theorem BOne.forbid (D : BOne h z E d c a b e) : Forbidden a b e d := by
  intro F _ _ _ _ X Z H hx
  obtain ⟨Y,h₁,h₂⟩ := recover H hx c
  let f := assign E.forms X Y Z
  have hf : f E.x = X := assign_a _ _ _ _
  have hy : f E.y = Y := assign_b _ _ _ _
  have hz : f z = Z := assign_c _ _ _ _
  apply unit_impossible (f := f) (x := E.x) D.only.sq.base _ (by rwa [hf])
  apply D.model
  · rw [hz,H.zz]
  · rw [hf,hy,hz,h₁]
  rw [hf,hy,hz]
  exact h₂

end
end G10
end QR3
end PU2
