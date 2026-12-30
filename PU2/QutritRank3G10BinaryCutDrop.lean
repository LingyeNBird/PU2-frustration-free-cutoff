module

public import PU2.QutritRank3G10BinaryCutInvariant

@[expose] public section


/-!
# Cubic plateau bound in either orientation

A nonzero plateau would create a finite-dimensional realization with
invertible first letter. A prohibition of such realizations therefore
forces a strict decrease, up to zero. Opposite multiplication handles
surjectivity from the right.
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

variable {a b c d : ℂ}

def Forbidden (a b c d : ℂ) : Prop :=
  ∀ {F : Type} [Ring F] [Algebra ℂ F] [FiniteDimensional ℂ F] [Nontrivial F] {X Z : F},
    Cubic X Z a b c d → IsUnit X → False

def EventuallyOnto (a b c d : ℂ) : Prop :=
  ∀ {F : Type} [Ring F] [Algebra ℂ F] [FiniteDimensional ℂ F] {X Z : F},
    Cubic X Z a b c d → ∃ n, Onto X Z X n

open MulOpposite

lemma Cubic.flip (H : Cubic X Z a b c d) : Cubic (op X) (op Z) a (-d) c (-b) := by
  constructor
  · apply unop_injective
    exact H.zz
  apply unop_injective
  simp only [unop_mul,unop_sub,unop_add,unop_smul,unop_op,← mul_assoc]
  rw [H.zxz]
  module

lemma Forbidden.flip (H : Forbidden a b c d) : Forbidden a (-d) c (-b) := by
  intro F _ _ _ _ X Z H' hx
  have hh := H'.flip
  rw [neg_neg,neg_neg] at hh
  apply H hh
  obtain ⟨x,rfl⟩ := hx
  exact ⟨⟨op (x : F),op ((x⁻¹ : Fˣ) : F),unop_injective x.inv_val,unop_injective x.val_inv⟩,rfl⟩

lemma no_unbounded [FiniteDimensional ℂ F] (hh : Cubic X Z a b c d) (hf : Forbidden a b c d)
    (ho : EventuallyOnto a b c d) (hne : ∀ i, part X Z i ≠ ⊥) : False := by
  obtain ⟨m,hm⟩ := ho hh
  obtain ⟨S,hs,U,V,G,hu⟩ := cubic_unit hh hm hne
  have : Nontrivial S := Module.nontrivial_of_finrank_pos (Submodule.one_le_finrank_iff.mpr hs)
  exact hf G hu

lemma no_stall (H : Cubic X Z a b c d) (hf : Forbidden a b c d)
    (ho : EventuallyOnto a b c d) (R : Stall X Z T n) : False :=
  no_unbounded (F := Stall.Mat X Z n) (H.transport R) hf ho R.unbounded

lemma Cubic.drop (H : Cubic X Z a b c d) (hf : Forbidden a b c d)
    (ho : EventuallyOnto a b c d) (ht : T ∈ part X Z 1) (he : Onto X Z T k)
    (hl : k+2 ≤ n) : finrank ℂ (part X Z (n+1)) ≤ finrank ℂ (part X Z n) - 1 := by
  have hh := (he.later (by omega : k ≤ n)).le ht
  by_cases hz : finrank ℂ (part X Z n) = 0
  · omega
  apply Nat.le_sub_one_of_lt
  apply lt_of_le_of_ne hh
  intro h₀
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  exact no_stall H hf ho (show Stall X Z T m from
    ⟨ht,he.later (by omega),h₀.symm,Nat.pos_of_ne_zero hz⟩)

lemma Cubic.zero_after (H : Cubic X Z a b c d) (hf : Forbidden a b c d)
    (ho : EventuallyOnto a b c d) (ht : T ∈ part X Z 1) (he : Onto X Z T k)
    (hl : k+2 ≤ n) (hi : n + finrank ℂ (part X Z n) ≤ m) :
    Dead X Z m 1 := by
  have hh : ∀ j, finrank ℂ (part X Z (n+j)) ≤ finrank ℂ (part X Z n) - j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have ht' := H.drop hf ho ht he (by omega : k+2 ≤ n+j)
      exact ht'.trans ((Nat.sub_le_sub_right ih 1).trans (Nat.sub_sub _ _ _).le)
  apply dead
  have hu := hh (m-n)
  rw [Nat.add_sub_of_le (by omega : n ≤ m)] at hu
  omega


omit [Algebra ℂ F] in
lemma op_word (H : Word X Z Z n U) : Word (op X) (op Z) (op Z) n (op U) := by
  have h₁ : Word (op X) (op Z) (op Z) 1 (op X) := by
    simpa only [one_mul] using (Word.start (x := op X) (y := op Z) (z := op Z)).xstep
  have h₂ : Word (op X) (op Z) (op Z) 1 (op Z) := by
    simpa only [one_mul] using (Word.start (x := op X) (y := op Z) (z := op Z)).ystep
  induction H with
  | start => exact .start
  | @xstep n W _ ih => rw [op_mul,add_comm]; exact concat h₁ ih
  | @ystep n W _ ih => rw [op_mul,add_comm]; exact concat h₂ ih
  | @zstep n W _ ih => rw [op_mul,add_comm]; exact concat h₂ ih

omit [Algebra ℂ F] in
theorem dead_original (H : Dead (op X) (op Z) n 1) : Dead X Z n 1 := by
  apply dead_of_words
  intro U hU
  have he := Binary.of_dead H (op_word hU)
  rw [mul_one] at he
  exact op_injective he

end Graded

end
end G10
end QR3
end PU2
