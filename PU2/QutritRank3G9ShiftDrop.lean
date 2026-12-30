module

public import PU2.QutritRank3G9Projection
public import PU2.QutritRank3G9RightModule

@[expose] public section


/-!
# A strict drop after the first left shift

A surjective left shift remains surjective in later degrees. At a
positive plateau it becomes an isomorphism. Undoing it after each
right multiplication gives a constant right module. Lifting the input
once from the preceding degree verifies its quadratic equations.
-/
namespace PU2.QR3.G9
open QBranch QBoundary QFront QWord EdgeRank QSkew
open scoped BigOperators Matrix Pointwise
noncomputable section

variable {h : TwoQuditOp 3} {a b u v w x y z t : V} {m n : ℕ}

variable {k i : ℕ}

/-- Left multiplication by w generates the next binary degree. -/
structure Shift (h : TwoQuditOp 3) (a w : V) (n : ℕ) : Prop where
  binary : ev w a = 0
  onto : ∀ Y ∈ S h a (n+1), ∃ X ∈ S h a n, symb h w * X = Y

namespace Shift
variable (H : Shift h a w n)

include H in
theorem next : Shift h a w (n+1) := by
  refine ⟨H.binary,?_⟩
  change S h a (n+2) ≤ (S h a (n+1)).map (LinearMap.mulLeft ℂ (symb h w))
  rw [S_next,Submodule.mul_le]
  intro X hX Y hY
  obtain ⟨B,hB,rfl⟩ := H.onto _ hX
  obtain ⟨y,hy,rfl⟩ := from_letters hY
  exact ⟨_,S_right hy hB,(mul_assoc _ _ _).symm⟩

include H in
theorem later (hm : n ≤ m) : Shift h a w m := by
  induction m, hm using Nat.le_induction with
  | base => exact H
  | succ _ _ ih => exact ih.next

def left (H : Shift h a w n) : S h a n →ₗ[ℂ] S h a (n+1) where
  toFun X := ⟨_,S_left H.binary X.property⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (mul_smul_comm _ _ _)

lemma left_apply (X : S h a n) : (H.left X).val = symb h w * X.val := rfl

lemma surj : Function.Surjective H.left := by
  intro Y
  obtain ⟨X,hX,he⟩ := H.onto _ Y.property
  exact ⟨⟨X,hX⟩,Subtype.ext he⟩

include H in
theorem bound : size h a (n+1) ≤ size h a n :=
  LinearMap.finrank_le_finrank_of_surjective H.surj

include H in
theorem nonincrease (hm : n ≤ m) : size h a m ≤ size h a n := by
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (H.later hm).bound.trans ih

end Shift

def appendAt (hc : S h a n * LinearMap.range (symb h) = S h a (n+1)) (i : Fin 3) :
    S h a n →ₗ[ℂ] S h a (n+1) where
  toFun X := ⟨X.val * symb h (unitV i),by
    rw [← hc]
    exact Submodule.mul_mem_mul X.property (LinearMap.mem_range_self _ _)⟩
  map_add' _ _ := Subtype.ext (add_mul _ _ _)
  map_smul' _ _ := Subtype.ext (smul_mul_assoc _ _ _)

lemma appendAt_generates (hc : S h a n * LinearMap.range (symb h) = S h a (n+1)) :
    Generates (appendAt hc) := by
  intro φ hh Y
  obtain ⟨ψ,he⟩ := φ.exists_extend
  have ht : S h a (n+1) ≤ LinearMap.ker ψ := by
    apply test_product (S_next h a n)
    intro i B hb
    exact (LinearMap.congr_fun he (appendAt hc i ⟨B,hb⟩)).trans (hh _ _)
  exact (LinearMap.congr_fun he Y).symm.trans (LinearMap.mem_ker.mp (ht Y.property))

lemma appendAt_bond (hc : S h a n * LinearMap.range (symb h) = S h a (n+1))
    (hd : S h a (n+1) * LinearMap.range (symb h) = S h a (n+2)) :
    Bond h (appendAt hc) (appendAt hd) := by
  intro X M hm
  apply Subtype.ext
  rw [Submodule.coe_sum]
  exact append_row X.val hm

lemma generate_back {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module ℂ X] [Module ℂ Y]
    {T : Fin 3 → X →ₗ[ℂ] Y} (G : Generates T) (e : X ≃ₗ[ℂ] Y) :
    Generates (fun i => e.symm.toLinearMap.comp (T i)) := by
  intro φ hf x
  have he := G (φ.comp e.symm.toLinearMap) hf (e x)
  exact (congrArg φ (e.symm_apply_apply x)).symm.trans he

lemma shift_bond (H : Shift h a w n)
    (hc : S h a n * LinearMap.range (symb h) = S h a (n+1))
    (hd : S h a (n+1) * LinearMap.range (symb h) = S h a (n+2))
    (e : S h a (n+1) ≃ₗ[ℂ] S h a (n+2))
    (he : ∀ X, (e X).val = symb h w * X.val) :
    let T := fun i => e.symm.toLinearMap.comp (appendAt hd i)
    Bond h T T := by
  intro T X M hm
  obtain ⟨Y,rfl⟩ := H.surj X
  have comm (i : Fin 3) : T i (H.left Y) = appendAt hc i Y := by
    apply e.injective
    change e (e.symm _) = _
    rw [e.apply_symm_apply]
    apply Subtype.ext
    rw [he]
    exact mul_assoc _ _ _
  apply e.injective
  rw [map_sum,map_zero]
  have step (p : Fin 3 × Fin 3) :
      e (M p • T p.2 (T p.1 (H.left Y))) = M p • appendAt hd p.2 (appendAt hc p.1 Y) := by
    rw [map_smul,comm]
    exact congrArg (M p • ·) (e.apply_symm_apply _)
  simp only [step]
  exact appendAt_bond hc hd Y M hm

/-- A plateau at the second shift would extend to all lengths. -/
theorem Shift.drop (H : Shift h a w n) (F : FinCase h)
    (hc : S h a n * LinearMap.range (symb h) = S h a (n+1))
    (hd : S h a (n+1) * LinearMap.range (symb h) = S h a (n+2))
    (hp : 0 < size h a (n+1)) : size h a (n+2) < size h a (n+1) := by
  by_contra! hn
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm hn H.next.bound)).mpr H.next.surj
  let e := LinearEquiv.ofBijective _ ⟨hi,H.next.surj⟩
  let T := fun i => e.symm.toLinearMap.comp (appendAt hd i)
  have hl : ∃ X : S h a (n+1), X ≠ 0 := by
    obtain ⟨X,hX,hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Submodule.one_le_finrank_iff.mp hp)
    exact ⟨⟨X,hX⟩,fun he => hx (congrArg Subtype.val he)⟩
  let R : RightModule h (fun _ => ↥(S h a (n+1))) :=
    ⟨fun _ => T,fun _ => generate_back (appendAt_generates hd) e,
      fun _ => shift_bond H hc hd e H.next.left_apply,fun _ => hl⟩
  exact F.finite R.survives

theorem Fan.strict (A : Fan h a) (hs : Stops (revOp h) k a) (hn : k+1 ≤ n)
    (H : Shift h a w n) (hp : 0 < size h a (n+1)) :
    size h a (n+2) < size h a (n+1) :=
  H.drop A.base (A.right_closed hs hn) (A.right_closed hs (by omega)) hp

theorem Fan.cost (A : Fan h a) (hs : Stops (revOp h) k a) (hn : k+1 ≤ n)
    (H : Shift h a w n) (hm : n+1 ≤ m) (hp : 0 < size h a m) :
    size h a m + m ≤ size h a n + (n+1) := by
  induction m, hm using Nat.le_induction with
  | base => exact Nat.add_le_add_right H.bound _
  | succ m hm ih =>
    obtain ⟨j,rfl⟩ : ∃ j, m = j+1 := ⟨m-1,by omega⟩
    have hl := (H.later (by omega : n ≤ j+1)).bound
    have hp' := hp.trans_le hl
    have hh := A.strict hs (by omega : k+1 ≤ j) (H.later (by omega)) hp'
    change size h a (j+1+1) < size h a (j+1) at hh
    specialize ih hp'
    omega

/-- The binary degree in (102) is zero. -/
theorem Fan.shift_zero (A : Fan h a) (hs : Stops (revOp h) k a) (hn : k+1 ≤ n)
    (H : Shift h a w n) (hm : size h a n + (n+1) ≤ m) : S h a m = ⊥ := by
  apply S_eq_bot
  by_contra he
  have hh := A.cost hs hn H (by omega : n+1 ≤ m) (Nat.pos_of_ne_zero he)
  omega

theorem Fan.shift_cutoff (A : Fan h a) (hs : Stops (revOp h) k a) (hn : k+1 ≤ n)
    (H : Shift h a w n) (hm : size h a n + (n+1) + k + 1 ≤ m) :
    ¬ IsFF1DOpenQ h m :=
  A.binary_cutoff hs (A.shift_zero hs hn H le_rfl) hm

end
end PU2.QR3.G9
