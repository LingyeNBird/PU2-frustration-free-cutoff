module

public import PU2.QutritRank3G9Directions
public import PU2.QutritRank3G9Prolong

@[expose] public section


/-!
# The fourth binary degree at height one

If the dimensions in degrees two through four are 3, 4, 5, the three
crossing relations are independent and account for the entire kernel.
Both right multiplications are defined by the height-one closure. The
prolongation theorem therefore excludes this case.
-/
namespace PU2.QR3.G9
open QBranch QBoundary QFront QWord EdgeRank QSkew
open scoped BigOperators Matrix Pointwise
noncomputable section

variable {h : TwoQuditOp 3} {a b u v w x y z t : V} {m n : ℕ}

namespace Duo

variable (D : Duo a x y)

def build (D : Duo a x y) (h : TwoQuditOp 3) (n : ℕ) :
    (↥(S h a n) × ↥(S h a n)) →ₗ[ℂ] S h a (n+1) :=
  (lead h n D.first).coprod (lead h n D.second)

lemma build_val (U V : S h a n) :
    (D.build h n (U,V)).val = symb h x * U.val + symb h y * V.val := rfl

lemma build_onto (h : TwoQuditOp 3) (n : ℕ) : Function.Surjective (D.build h n) := by
  intro X
  obtain ⟨B,hB,C,hC,he⟩ := D.head X.property
  exact ⟨(⟨B,hB⟩,⟨C,hC⟩),Subtype.ext he.symm⟩

lemma build_mix (r s : ℂ) (U : S h a n) :
    (D.build h n (r • U,s • U)).val = symb h (r • x + s • y) * U.val := by
  rw [build_val,map_add,map_smul,map_smul,add_mul,smul_mul_assoc,smul_mul_assoc]
  exact congrArg₂ (· + ·) (mul_smul_comm _ _ _) (mul_smul_comm _ _ _)

lemma square (hc : S h a n * LinearMap.range (symb h) = S h a (n+1))
    (hd : S h a (n+1) * LinearMap.range (symb h) = S h a (n+2))
    (i : Fin 3) (U V : S h a n) :
    appendAt hd i (D.build h n (U,V)) =
      D.build h (n+1) (appendAt hc i U,appendAt hc i V) := by
  apply Subtype.ext
  rw [build_val]
  change (symb h x * U.val + symb h y * V.val) * symb h (unitV i) = _
  rw [add_mul,mul_assoc,mul_assoc]
  rfl

end Duo

lemma kernel_of_dimensions
    {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module ℂ X] [Module ℂ Y] [Module ℂ Z]
    [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] [FiniteDimensional ℂ Z]
    {U : X →ₗ[ℂ] Y × Y} {L : Y × Y →ₗ[ℂ] Z}
    (hi : Function.Injective U) (ho : Function.Surjective L) (hk : ∀ x, L (U x) = 0)
    (he : Module.finrank ℂ X + Module.finrank ℂ Z = Module.finrank ℂ Y + Module.finrank ℂ Y) :
    LinearMap.ker L = LinearMap.range U := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨b,rfl⟩
    exact LinearMap.mem_ker.mpr (hk _)
  rw [LinearMap.finrank_range_of_inj hi]
  have hh := LinearMap.finrank_range_add_finrank_ker L
  rw [Module.finrank_prod,LinearMap.range_eq_top.mpr ho,finrank_top] at hh
  omega

namespace Turn

variable (T : Turn h a)

lemma coefficients (D : Duo a x y) :
    ∃ c : Rule, c.1.1 • x + c.1.2 • y = T.σ y ∧ c.2.1 • x + c.2.2 • y = -T.σ x := by
  obtain ⟨r,s,hr⟩ := D.expand (T.binary D.second)
  obtain ⟨t,l,ht⟩ := D.expand (T.binary D.first)
  exact ⟨((r,s),(-t,-l)),hr.symm,by
    change (-t) • x + (-l) • y = -T.σ x
    rw [ht,neg_smul,neg_smul,neg_add]⟩

include T in
theorem lift_kernel (D : Duo a x y) (h₁ : size h a n + 1 = size h a (n+1))
    (h₂ : size h a (n+1) + 1 = size h a (n+2)) :
    ∃ c : Rule, LinearMap.ker (D.build h (n+1)) = LinearMap.range (crossing c (D.build h n)) := by
  obtain ⟨c,hc,hd⟩ := T.coefficients D
  have he (U : S h a n) :
      crossing c (D.build h n) U =
        (lead h n (T.binary D.second) U, -lead h n (T.binary D.first) U) := by
    rw [crossing_apply]
    apply Prod.ext
    · apply Subtype.ext
      change (D.build h n (_,_)).val = _
      rw [D.build_mix,hc]
      rfl
    apply Subtype.ext
    change (D.build h n (_,_)).val = _
    rw [D.build_mix,hd,map_neg,neg_mul]
    rfl
  refine ⟨c,kernel_of_dimensions ?_ (D.build_onto _ _) ?_ ?_⟩
  · intro U V he'
    rw [he,he] at he'
    exact T.injective (T.binary D.second) ((T.duo D).ny) (by omega : size h a n < size h a (n+1))
      (congrArg Prod.fst he')
  · intro U
    rw [he]
    apply Subtype.ext
    rw [D.build_val]
    change symb h x * (symb h (T.σ y) * U.val) +
      symb h y * -(symb h (T.σ x) * U.val) = 0
    rw [mul_neg,← mul_assoc,← mul_assoc,T.swap D.first D.second,add_neg_cancel]
  change size h a n + size h a (n+2) = size h a (n+1) + size h a (n+1)
  omega

include T in
lemma two_increases (F : FinCase h)
    (hc : S h a n * LinearMap.range (symb h) = S h a (n+1))
    (hd : S h a (n+1) * LinearMap.range (symb h) = S h a (n+2))
    (h₁ : size h a n + 1 = size h a (n+1))
    (h₂ : size h a (n+1) + 1 = size h a (n+2)) : False := by
  obtain ⟨x,y,D⟩ := duo_exists T.na
  obtain ⟨c,hk⟩ := T.lift_kernel D h₁ h₂
  have H : Prolong h c (D.build h n) (D.build h (n+1)) (appendAt hc) (appendAt hd) :=
    ⟨D.build_onto _ _,D.build_onto _ _,hk,D.square hc hd,appendAt_generates hc,
      appendAt_generates hd,appendAt_bond hc hd⟩
  exact F.finite (H.survives (by change 0 < size h a (n+1); omega)
    (by change size h a (n+1) ≤ size h a (n+2); omega))

include T in
theorem fourth (C : Chain h a z 1) : size h a 4 ≤ 4 := by
  have h₂ := C.two le_rfl
  have h₃ := T.growth 2
  have h₄ := T.growth 3
  change size h a 3 ≤ size h a 2 + 1 at h₃
  change size h a 4 ≤ size h a 3 + 1 at h₄
  by_contra! hh
  exact T.two_increases C.fan.base (C.fan.right_closed C.stops (by decide : 1+1 ≤ 2))
    (C.fan.right_closed C.stops (by decide)) (by change size h a 2 + 1 = size h a 3; omega)
    (by change size h a 3 + 1 = size h a 4; omega)

include T in
theorem one (C : Chain h a z 1) : ¬ IsFF1DOpenQ h 11 := by
  have h₄ := T.fourth C
  obtain ⟨w,H⟩ := T.shift (n := 3) h₄
  exact C.fan.shift_cutoff C.stops (by decide) H (by change size h a 4 + 5 + 1 + 1 ≤ 11; omega)

end Turn

end
end PU2.QR3.G9
