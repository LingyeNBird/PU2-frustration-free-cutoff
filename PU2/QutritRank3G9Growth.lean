module

public import PU2.QutritRank3G9BinaryJ

@[expose] public section


/-!
# One extra binary word

At an invertible binary row, every nonzero left letter accounts for
all but at most one dimension of the next binary degree. At a product
row xy the missing word for the left letter y is an ordinary power of
x. These assertions need no choice of a monomial order.
-/
namespace PU2.QR3.G9
open QBranch QBoundary QFront QWord EdgeRank QSkew
open scoped BigOperators Matrix Pointwise
noncomputable section

variable {h : TwoQuditOp 3} {a b u v w x y z t : V} {m n : ℕ}

lemma Duo.head (D : Duo a x y) {A : Word h} (ha : A ∈ S h a (n+1)) :
    ∃ X ∈ S h a n, ∃ Y ∈ S h a n, A = symb h x * X + symb h y * Y := by
  rw [S_head] at ha
  refine Submodule.mul_induction_on (C := fun A =>
    ∃ X ∈ S h a n, ∃ Y ∈ S h a n, A = symb h x * X + symb h y * Y) ha ?_ ?_
  · intro B hb T ht
    obtain ⟨c,d,rfl⟩ := D.words hb
    exact ⟨_,Submodule.smul_mem _ c ht,_,Submodule.smul_mem _ d ht,
      by rw [add_mul,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm]⟩
  rintro _ _ ⟨X,hx,Y,hy,rfl⟩ ⟨U,hu,W,hw,rfl⟩
  exact ⟨_,Submodule.add_mem _ hx hu,_,Submodule.add_mem _ hy hw,
    by rw [mul_add,mul_add,add_add_add_comm]⟩

def lead (h : TwoQuditOp 3) (n : ℕ) (hx : ev x a = 0) : S h a n →ₗ[ℂ] S h a (n+1) where
  toFun X := ⟨_,S_left hx X.property⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (mul_smul_comm _ _ _)

lemma lead_apply (hx : ev x a = 0) (B : S h a n) :
    (lead h n hx B).val = symb h x * B.val := rfl

lemma lead_onto (hx : ev x a = 0) : Function.Surjective (lead h n hx) ↔ Shift h a x n := by
  constructor
  · intro H
    refine ⟨hx,?_⟩
    intro A hA
    obtain ⟨B,hB⟩ := H ⟨A,hA⟩
    exact ⟨_,B.property,congrArg Subtype.val hB⟩
  intro H A
  obtain ⟨B,hB,he⟩ := H.onto _ A.property
  exact ⟨⟨B,hB⟩,Subtype.ext he⟩

/-- All words can be expressed using a fixed first letter and one exception. -/
def Extra (h : TwoQuditOp 3) (a x : V) (n : ℕ) (W : Word h) : Prop :=
  ∀ A ∈ S h a (n+1), ∃ X ∈ S h a n, ∃ c : ℂ, A = symb h x * X + c • W

lemma Duo.extra_zero (D : Duo a x y) (h : TwoQuditOp 3) : Extra h a x 0 (symb h y) := by
  intro A ha
  rw [S_one] at ha
  obtain ⟨c,d,rfl⟩ := D.words ha
  exact ⟨_,Submodule.smul_mem _ c (S_unit _ _),d,by rw [mul_smul_comm,mul_one]⟩

lemma pair_scalar_rank (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] :
    Module.finrank ℂ (E × ℂ) = Module.finrank ℂ E + 1 := by
  rw [Module.finrank_prod,Module.finrank_self]

namespace Extra
variable {W : Word h} (H : Extra h a x n W)

include H in
lemma rank (hx : ev x a = 0) :
    size h a (n+1) ≤ Module.finrank ℂ (LinearMap.range (lead h n hx)) + 1 := by
  let U := LinearMap.range (lead h n hx)
  let f : (↥U × ℂ) →ₗ[ℂ] Word h := {
    toFun := fun p => p.1.val.val + p.2 • W
    map_add' := fun p q => by
      change p.1.val.val + q.1.val.val + (p.2+q.2) • W = _
      rw [add_smul,add_add_add_comm]
    map_smul' := fun c p => by
      change c • p.1.val.val + (c * p.2) • W = c • (p.1.val.val + p.2 • W)
      rw [smul_add,smul_smul] }
  have he : S h a (n+1) ≤ LinearMap.range f := by
    intro A ha
    obtain ⟨B,hb,c,rfl⟩ := H _ ha
    let X : S h a n := ⟨B,hb⟩
    exact ⟨(⟨_,LinearMap.mem_range_self (lead h n hx) X⟩,c),rfl⟩
  have ht := (Submodule.finrank_mono he).trans (LinearMap.finrank_range_le f)
  exact ht.trans_eq (pair_scalar_rank ↥U)

include H in
lemma growth (hx : ev x a = 0) : size h a (n+1) ≤ size h a n + 1 :=
  (H.rank hx).trans (Nat.add_le_add_right (LinearMap.finrank_range_le _) _)

include H in
lemma injective (hx : ev x a = 0) (hn : size h a n < size h a (n+1)) :
    Function.Injective (lead h n hx) := by
  have ht := H.rank hx
  have hr := LinearMap.finrank_range_add_finrank_ker (lead h n hx)
  change _ + _ = size h a n at hr
  rw [← LinearMap.ker_eq_bot]
  by_contra hh
  have := Submodule.one_le_finrank_iff.mpr hh
  omega

include H in
lemma shift (hx : ev x a = 0) (he : W = 0) : Shift h a x n := by
  refine ⟨hx,?_⟩
  intro A ha
  obtain ⟨B,hB,c,rfl⟩ := H _ ha
  exact ⟨B,hB,by rw [he,smul_zero,add_zero]⟩

end Extra

namespace Turn
variable (T : Turn h a)

include T in
theorem extra (D : Duo a x y) (n : ℕ) : ∃ W, Extra h a x n W := by
  induction n generalizing x y with
  | zero => exact ⟨_,D.extra_zero _⟩
  | succ n ih =>
    obtain ⟨W,H⟩ := ih (T.duo D)
    refine ⟨symb h y * W,?_⟩
    intro A ha
    obtain ⟨U,hu,V,hv,rfl⟩ := D.head ha
    obtain ⟨B,hb,c,rfl⟩ := H _ hv
    exact ⟨_,Submodule.add_mem _ hu (S_left (T.binary D.second) hb),c,by
      rw [mul_add,mul_smul_comm,← mul_assoc,T.swap D.second D.first,mul_assoc,
        mul_add,add_assoc]⟩

include T in
theorem growth (n : ℕ) : size h a (n+1) ≤ size h a n + 1 := by
  obtain ⟨_,_,D⟩ := duo_exists T.na
  obtain ⟨_,H⟩ := T.extra D n
  exact H.growth D.first

include T in
theorem injective (hx : ev x a = 0) (hn : x ≠ 0) (he : size h a n < size h a (n+1)) :
    Function.Injective (lead h n hx) := by
  obtain ⟨y,hy,hi⟩ := second_of_two (plane_dim T.na).ge hn
  obtain ⟨_,H⟩ := T.extra (show Duo a x y from
    ⟨T.na,hx,(ev_comm _ _).trans (LinearMap.mem_ker.mp hy),hi⟩) n
  exact H.injective hx he

end Turn

lemma product_extra (D : Duo a x y) (P : Factor h x y) (n : ℕ) :
    Extra h a y n (symb h x ^ (n+1)) := by
  induction n with
  | zero => rw [pow_one]; exact D.flip.extra_zero _
  | succ n ih =>
    intro A ha
    obtain ⟨U,hu,V,hv,rfl⟩ := D.flip.head ha
    obtain ⟨B,_,c,rfl⟩ := ih _ hv
    exact ⟨U,hu,c,by
      rw [mul_add,mul_smul_comm,← mul_assoc,product_word P,zero_mul,zero_add,pow_succ' _ (n+1)]⟩

end
end PU2.QR3.G9
