module

public import PU2.QutritRank3G10BinaryCutPieces

@[expose] public section


/-!
# A finite matrix representation from an equality of dimensions

If left multiplication by T is onto in all degrees from n and is
bijective from degree n+2 to n+3, transport the two right actions
back across that bijection. All cubic relations hold on this fixed
space. The two images span, giving nonzero products in every length.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module QSkew
namespace Graded
variable {F : Type} [Ring F] [Algebra ℂ F]
variable {X Z U V W T : F} {i j k : ℕ}

structure Stall (X Z T : F) (n : ℕ) : Prop where
  mem : T ∈ part X Z 1
  onto : Onto X Z T n
  eq : finrank ℂ (part X Z (n+2)) = finrank ℂ (part X Z (n+3))
  pos : 0 < finrank ℂ (part X Z (n+2))

namespace Stall
abbrev Space (X Z : F) (n : ℕ) := ↥(part X Z (n+2))
abbrev Mat (X Z : F) (n : ℕ) := (Module.End ℂ (Space X Z n))ᵐᵒᵖ

variable (H : Stall X Z T n)
include H

lemma bij : Function.Bijective (act H.mem (n+2)) := by
  have hs := H.onto.next.next.surj H.mem
  have ht := LinearMap.finrank_range_add_finrank_ker (act H.mem (n+2))
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,H.eq] at ht
  exact ⟨LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.add_left_cancel
    (ht.trans (Nat.add_zero _).symm))),hs⟩

def bridge : Space X Z n ≃ₗ[ℂ] part X Z (n+3) := LinearEquiv.ofBijective _ H.bij

def append (hw : W ∈ part X Z 1) : Space X Z n →ₗ[ℂ] part X Z (n+3) where
  toFun a := ⟨a.val*W,product (n := n+2) (m := 1) a.property hw⟩
  map_add' _ _ := Subtype.ext (add_mul _ _ _)
  map_smul' _ _ := Subtype.ext (smul_mul_assoc _ _ _)

def right (hw : W ∈ part X Z 1) : Mat X Z n :=
  MulOpposite.op (H.bridge.symm.toLinearMap.comp (append (n := n) hw))

lemma coordinate (hw : W ∈ part X Z 1) (v : Space X Z n) :
    T * ((H.right hw).unop v).val = v.val * W :=
  congrArg Subtype.val (H.bridge.apply_symm_apply (append hw v))

lemma detect {v w : Space X Z n} (he : T*v.val = T*w.val) : v = w :=
  H.bij.1 (Subtype.ext he)

lemma lifted (v : Space X Z n) : ∃ A ∈ part X Z n, v.val = T*(T*A) := by
  obtain ⟨B,hb,he⟩ := H.onto.next _ v.property
  obtain ⟨A,ha,rfl⟩ := H.onto B hb
  exact ⟨A,ha,he.symm⟩

lemma first (hu : U ∈ part X Z 1) (v : Space X Z n) (ha : W ∈ part X Z n)
    (he : v.val = T*(T*W)) :
    ((H.right hu).unop v).val = T*(W*U) := by
  let w : Space X Z n := ⟨_,add_start H.mem (product ha hu)⟩
  exact congrArg Subtype.val (H.detect (v := (H.right hu).unop v) (w := w)
    (by rw [H.coordinate,he]; simp only [w,mul_assoc]))

lemma second (hu : U ∈ part X Z 1) (hv : V ∈ part X Z 1) (v : Space X Z n)
    (ha : W ∈ part X Z n) (he : v.val = T*(T*W)) :
    (((H.right hu * H.right hv).unop) v).val = W*U*V := by
  let w : Space X Z n := ⟨_,product (n := n+1) (m := 1) (product ha hu) hv⟩
  apply congrArg Subtype.val (a₂ := w)
  apply H.detect
  change T * ((H.right hv).unop ((H.right hu).unop v)).val = _
  rw [H.coordinate,H.first hu v ha he]
  simp only [w,mul_assoc]

def read (T : F) (v : Space X Z n) : Mat X Z n →ₗ[ℂ] F where
  toFun f := T * (f.unop v).val
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_smul_comm _ _ _

lemma triple {A : F} (hu : U ∈ part X Z 1) (hv : V ∈ part X Z 1)
    (hw : W ∈ part X Z 1) (v : Space X Z n) (ha : A ∈ part X Z n)
    (he : v.val = T*(T*A)) :
    read (T := T) v (H.right hu * H.right hv * H.right hw) = A*U*V*W := by
  change T * ((H.right hw).unop ((H.right hu * H.right hv).unop v)).val = _
  rw [H.coordinate,H.second hu hv v ha he]

lemma read_ext {C D : Mat X Z n}
    (he : ∀ (v : Space X Z n) (A : F), A ∈ part X Z n → v.val = T*(T*A) →
      read (T := T) v C = read (T := T) v D) : C = D := by
  apply MulOpposite.unop_injective
  apply LinearMap.ext
  intro v
  obtain ⟨A,ha,hv⟩ := H.lifted v
  exact H.detect (he v A ha hv)


abbrev leftX : Mat X Z n := H.right (x_mem X Z)
abbrev leftZ : Mat X Z n := H.right (z_mem X Z)

lemma generated (v : Space X Z n) :
    ∃ a b : Space X Z n, H.leftX.unop a + H.leftZ.unop b = v := by
  obtain ⟨A,ha,B,hb,he⟩ := split_end (add_start H.mem v.property)
  refine ⟨⟨A,ha⟩,⟨B,hb⟩,H.detect ?_⟩
  rw [Submodule.coe_add,mul_add,H.coordinate,H.coordinate]
  exact he.symm

lemma grow {M : Mat X Z n} (hne : M ≠ 0) : H.leftX*M ≠ 0 ∨ H.leftZ*M ≠ 0 := by
  by_contra! he
  apply hne
  apply MulOpposite.unop_injective
  apply LinearMap.ext
  intro v
  obtain ⟨a,b,rfl⟩ := H.generated v
  have h₁ : M.unop (H.leftX.unop a) = 0 := LinearMap.congr_fun (congrArg MulOpposite.unop he.1) a
  have h₂ : M.unop (H.leftZ.unop b) = 0 := LinearMap.congr_fun (congrArg MulOpposite.unop he.2) b
  rw [map_add,h₁,h₂,add_zero]
  rfl

theorem unbounded (j : ℕ) : part H.leftX H.leftZ j ≠ ⊥ := by
  have hh : ∃ M ∈ part H.leftX H.leftZ j, M ≠ (0 : Mat X Z n) := by
    induction j with
    | zero =>
      have : Nontrivial (Space X Z n) := Module.nontrivial_of_finrank_pos H.pos
      exact ⟨_,unit_mem _ _,one_ne_zero⟩
    | succ j ih =>
      obtain ⟨M,hM,h₀⟩ := ih
      rcases H.grow h₀ with h₁ | h₂
      · exact ⟨_,add_start (x_mem _ _) hM,h₁⟩
      exact ⟨_,add_start (z_mem _ _) hM,h₂⟩
  obtain ⟨M,hM,h₀⟩ := hh
  exact fun he => h₀ (by rwa [he,Submodule.mem_bot] at hM)

end Stall
end Graded

end
end G10
end QR3
end PU2
