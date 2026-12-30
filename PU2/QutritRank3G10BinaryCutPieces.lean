module

public import PU2.QutritRank3G10OneSideBinPredAlternating

@[expose] public section


/-!
# Homogeneous spaces of two generators

Work inside an arbitrary complex algebra, including an operator
algebra. The degree space is the span of the words of that length.
Every positive degree is obtained by multiplication at either end.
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

def part (X Z : F) (n : ℕ) : Submodule ℂ F := Submodule.span ℂ {U | Word X Z Z n U}

omit [Algebra ℂ F] in
lemma finite_words (X Z : F) (n : ℕ) : Set.Finite {U | Word X Z Z n U} := by
  induction n with
  | zero =>
    apply (Set.finite_singleton 1).subset
    intro U hU
    cases hU
    exact Set.mem_singleton _
  | succ n ih =>
    apply ((ih.image fun u => u*X).union (ih.image fun u => u*Z)).subset
    intro U hU
    cases hU with
    | xstep h => exact Or.inl ⟨_,h,rfl⟩
    | ystep h => exact Or.inr ⟨_,h,rfl⟩
    | zstep h => exact Or.inr ⟨_,h,rfl⟩

instance part_finite (X Z : F) (n : ℕ) : FiniteDimensional ℂ (part X Z n) :=
  FiniteDimensional.span_of_finite ℂ (finite_words _ _ _)

lemma word_mem (hw : Word X Z Z n U) : U ∈ part X Z n := Submodule.subset_span hw

lemma unit_mem (X Z : F) : (1 : F) ∈ part X Z 0 := word_mem .start
lemma x_mem (X Z : F) : X ∈ part X Z 1 := by
  simpa only [one_mul] using (word_mem (X := X) (Z := Z) (Word.xstep .start))
lemma z_mem (X Z : F) : Z ∈ part X Z 1 := by
  simpa only [one_mul] using (word_mem (X := X) (Z := Z) (Word.zstep .start))

omit [Algebra ℂ F] in
lemma concat (hu : Word X Z Z n U) (hv : Word X Z Z m V) : Word X Z Z (n+m) (U*V) := by
  induction hv with
  | start => rwa [mul_one]
  | xstep _ ih => rw [← mul_assoc]; exact ih.xstep
  | ystep _ ih => rw [← mul_assoc]; exact ih.ystep
  | zstep _ ih => rw [← mul_assoc]; exact ih.zstep

lemma product (hu : U ∈ part X Z n) (hv : V ∈ part X Z m) : U*V ∈ part X Z (n+m) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · intro A ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · exact fun B hb => word_mem (concat ha hb)
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro a b _ _ he hf
      rw [mul_add]
      exact Submodule.add_mem _ he hf
    · intro c a _ he
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ _ he
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro a b _ _ he hf
    rw [add_mul]
    exact Submodule.add_mem _ he hf
  intro c a _ he
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ _ he

lemma add_start (hu : U ∈ part X Z 1) (hv : V ∈ part X Z m) : U*V ∈ part X Z (m+1) :=
  Nat.add_comm 1 m ▸ product hu hv

lemma split_end (hu : U ∈ part X Z (n+1)) :
    ∃ A ∈ part X Z n, ∃ B ∈ part X Z n, U = A*X + B*Z := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · intro W hW
    cases hW with
    | xstep h => exact ⟨_,word_mem h,0,Submodule.zero_mem _,by rw [zero_mul,add_zero]⟩
    | ystep h => exact ⟨0,Submodule.zero_mem _,_,word_mem h,by rw [zero_mul,zero_add]⟩
    | zstep h => exact ⟨0,Submodule.zero_mem _,_,word_mem h,by rw [zero_mul,zero_add]⟩
  · exact ⟨0,Submodule.zero_mem _,0,Submodule.zero_mem _,by simp⟩
  · rintro _ _ _ _ ⟨A,ha,B,hb,rfl⟩ ⟨C,hc,D,hd,rfl⟩
    exact ⟨_,Submodule.add_mem _ ha hc,_,Submodule.add_mem _ hb hd,by rw [add_mul,add_mul]; abel⟩
  rintro c _ _ ⟨A,ha,B,hb,rfl⟩
  exact ⟨_,Submodule.smul_mem _ c ha,_,Submodule.smul_mem _ c hb,
    by rw [smul_add,smul_mul_assoc,smul_mul_assoc]⟩

lemma scalar (hu : U ∈ part X Z 0) : ∃ c : ℂ, c • (1 : F) = U := by
  apply Submodule.mem_span_singleton.mp
  exact (show part X Z 0 ≤ Submodule.span ℂ {(1 : F)} from Submodule.span_le.mpr
    (by intro a ha; cases ha; exact Submodule.mem_span_singleton_self _)) hu


lemma split_start (hu : U ∈ part X Z (n+1)) :
    ∃ A ∈ part X Z n, ∃ B ∈ part X Z n, U = X*A + Z*B := by
  induction n generalizing U with
  | zero =>
    obtain ⟨A,ha,B,hb,rfl⟩ := split_end hu
    obtain ⟨i,rfl⟩ := scalar ha
    obtain ⟨j,rfl⟩ := scalar hb
    exact ⟨_,ha,_,hb,by simp only [smul_mul_assoc,mul_smul_comm,mul_one,one_mul]⟩
  | succ n ih =>
    obtain ⟨A,ha,B,hb,rfl⟩ := split_end hu
    obtain ⟨C,hc,D,hd,rfl⟩ := ih ha
    obtain ⟨G,hg,J,hj,rfl⟩ := ih hb
    exact ⟨_,Submodule.add_mem _ (product hc (x_mem X Z)) (product hg (z_mem X Z)),
      _,Submodule.add_mem _ (product hd (x_mem X Z)) (product hj (z_mem X Z)),
      by simp only [mul_add,add_mul,mul_assoc]; abel⟩

theorem dead (hz : finrank ℂ (part X Z n) = 0) : Dead X Z n 1 := by
  apply dead_of_words
  intro U hu
  have he := word_mem hu
  rwa [Submodule.finrank_eq_zero.mp hz,Submodule.mem_bot] at he

def Onto (X Z T : F) (n : ℕ) : Prop :=
  ∀ W ∈ part X Z (n+1), ∃ U ∈ part X Z n, T*U = W

lemma Onto.next (H : Onto X Z T n) : Onto X Z T (n+1) := by
  intro W hw
  obtain ⟨A,ha,B,hb,rfl⟩ := split_end hw
  obtain ⟨C,hc,rfl⟩ := H A ha
  obtain ⟨D,hd,rfl⟩ := H B hb
  exact ⟨_,Submodule.add_mem _ (product hc (x_mem X Z)) (product hd (z_mem X Z)),
    by rw [mul_add,mul_assoc,mul_assoc]⟩

lemma Onto.later (H : Onto X Z T n) (hl : n ≤ m) : Onto X Z T m := by
  induction m,hl using Nat.le_induction with
  | base => exact H
  | succ _ _ ih => exact ih.next

def act {X Z T : F} (ht : T ∈ part X Z 1) (n : ℕ) : part X Z n →ₗ[ℂ] part X Z (n+1) where
  toFun w := ⟨T*w.val,add_start ht w.property⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (mul_smul_comm _ _ _)

lemma Onto.surj (H : Onto X Z T n) (ht : T ∈ part X Z 1) :
    Function.Surjective (act ht n) := by
  intro w
  obtain ⟨U,hu,he⟩ := H _ w.property
  exact ⟨⟨U,hu⟩,Subtype.ext he⟩

lemma Onto.le (H : Onto X Z T n) (ht : T ∈ part X Z 1) :
    finrank ℂ (part X Z (n+1)) ≤ finrank ℂ (part X Z n) :=
  LinearMap.finrank_le_finrank_of_surjective (H.surj ht)

lemma Onto.cumulative (H : Onto X Z T n) (ht : T ∈ part X Z 1) (hl : n ≤ m) :
    finrank ℂ (part X Z m) ≤ finrank ℂ (part X Z n) := by
  induction m,hl using Nat.le_induction with
  | base => exact le_rfl
  | succ m h ih => exact ((H.later h).le ht).trans ih

end Graded

end
end G10
end QR3
end PU2
