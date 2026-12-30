module

public import PU2.QutritRank3G10OffBinaryDouble
public import PU2.QutritRank3G10OffBinarySimple

@[expose] public section


/-!
# The transition between two singular pairs

A kernel child starts with the singular source's prescribed target.
When that target is the other singular source, a transition takes one
site. Otherwise the next child is in the common kernel and on a line.
If it survives, that line selects one of the two sources. Conversely
these transitions can be lifted from arbitrary admissible tails, so
finiteness forbids cycles.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module
namespace Mixed
variable {E : Axes z} {c d e o : V} {i j k l p q r s : ℂ} {C : Node h z E}

lemma Distinct.diagonal (D : Distinct h z E c e i j) :
    Diagonal D.tree i j (Distinct.eval E i c) (Distinct.eval E i e)
      (Distinct.eval' E j c) (Distinct.eval' E j e) := by
  refine ⟨D.det,D.eval_det,D.left_imp,D.right_imp,?_⟩
  intro n F G
  rw [D.tests,D.read_x,D.read_y]
  rfl

namespace Node

lemma right_wing (C : Node h z E) {F : B h z (n+2)} (hf : F ∈ C.both i j n) :
    C.Y _ F ∈ C.turn.wing j n := by
  refine (C.turn.wing_mem _ _).mpr ⟨⟨F,rfl⟩,?_⟩
  rw [C.turn.lo_val,add_comm]
  exact ((C.both_mem _ _ _).mp hf).2

lemma left_wing (C : Node h z E) {F : B h z (n+2)} (hf : F ∈ C.both i j n) :
    C.X _ F ∈ C.wing i n :=
  (C.wing_mem _ _).mpr ⟨⟨F,rfl⟩,((C.both_mem _ _ _).mp hf).1⟩

lemma count_positive (C : Node h z E) (i : ℂ) (n : ℕ) :
    0 < C.count i (n+2) ↔ ∃ F ∈ C.wing i n, F ≠ 0 := by
  rw [C.count_eq,positive_sub]

lemma swap_both (C : Node h z E) (F : B h z (n+2)) :
    F ∈ C.turn.both j i n ↔ F ∈ C.both i j n := by
  rw [C.turn.both_mem,C.turn_L,C.turn_R,C.both_mem,and_comm]

end Node

namespace Diagonal
variable (H : Diagonal C i j p q r s)
include H

lemma direct (hi : i = 0) {F : B h z (n+2)} (hf : F ∈ C.wing i (n+1)) :
    C.Y _ F ∈ C.turn.wing j n := by
  have hx := C.wing_read hf
  rw [hi,neg_zero,zero_smul] at hx
  have ht := ((H.wing_eq F).mp hf).2
  rw [C.test_val,C.L_val,hx,map_zero,map_zero,smul_zero,add_zero,smul_zero,zero_add] at ht
  refine (C.turn.wing_mem _ _).mpr ⟨⟨F,rfl⟩,?_⟩
  rw [C.turn.lo_val,add_comm]
  exact cancel (H.left hi) ht

lemma direct_bound (hi : i = 0) (n : ℕ) : C.count i (n+3) ≤ C.turn.count j (n+2) := by
  rw [C.count_eq,C.turn.count_eq]
  exact line_inj _ (C.Y _) _ C.wing_detect (fun _ hh => H.direct hi hh)

lemma direct_lift (hi : i = 0) : TwoPaths.Extend (C.turn.count j) (C.count i) := by
  intro m hm hp
  obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2,by omega⟩
  obtain ⟨G,hg,hn⟩ := (C.turn.count_positive _ _).mp hp
  obtain ⟨F,hm,hx,hy⟩ := H.flip.parent hg
  have h₀ := (C.swap_both _).mp hm
  refine ⟨n+3,by omega,(C.count_positive _ (n+1)).mpr ⟨F,?_,?_⟩⟩
  · change C.X _ F = 0 at hy
    obtain ⟨h₁,h₂⟩ := (C.both_mem _ _ _).mp h₀
    rw [H.wing_eq,C.lo_val,C.test_val,h₁,h₂,hy,hi]
    simp
  exact fun he => hn (by rw [← hx,he,map_zero])

lemma pair_lift {G : B h z (n+2)} (hg : G ∈ C.both i j n)
    (he : slopeX i j p q • C.X n.succ G + slopeY i p q • C.Y n.succ G = 0)
    (hn : G ≠ 0) : 0 < C.count i (n+4) := by
  obtain ⟨F,hx,hy⟩ := H.flexible hg (-i) 1
  rw [one_smul] at hy
  refine (C.count_positive _ (n+2)).mpr ⟨F,H.follow ?_ ?_,?_⟩
  · rw [hy,hx]
  · rw [hy]
    exact he
  exact fun hh => hn (by rw [← hy,hh,map_zero])


lemma self_lift (hx : slopeX i j p q = 0) : TwoPaths.Extend (C.count i) (C.count i) := by
  intro m hm hp
  obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2,by omega⟩
  obtain ⟨G,hg,hn⟩ := (C.count_positive _ _).mp hp
  obtain ⟨F,hm,he,hy⟩ := H.parent hg
  refine ⟨n+4,by omega,H.pair_lift hm ?_ (fun hh => hn (by rw [← he,hh,map_zero]))⟩
  rw [hx,hy,zero_smul,smul_zero,zero_add]

lemma other_lift (hy : slopeY i p q = 0) : TwoPaths.Extend (C.turn.count j) (C.count i) := by
  intro m hm hp
  obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2,by omega⟩
  obtain ⟨G,hg,hn⟩ := (C.turn.count_positive _ _).mp hp
  obtain ⟨F,hm,he,hx⟩ := H.flip.parent hg
  change C.X _ F = 0 at hx
  refine ⟨n+4,by omega,H.pair_lift ((C.swap_both F).mp hm) ?_
    (fun hh => hn (by rw [← he,hh,map_zero]))⟩
  rw [hy,hx,zero_smul,smul_zero,zero_add]

lemma shifted (hi : i ≠ 0) (hy : slopeY i p q = 0) (n : ℕ) :
    C.count i (n+4) ≤ C.turn.count j (n+2) := by
  have hx := H.slope_ne.resolve_right (not_ne_iff.mpr hy)
  have ht {F : B h z (n+3)} (hf : F ∈ C.wing i (n+2)) : C.X _ (C.Y _ F) = 0 := by
    have hh := H.wing_line hf
    rw [hy,zero_smul,add_zero] at hh
    exact cancel hx hh
  rw [C.count_eq,C.turn.count_eq]
  refine line_inj _ ((C.Y (n+1)).comp (C.Y (n+2))) _ ?_ ?_
  · intro F hf he
    exact C.wing_detect F hf (C.detect _ (ht hf) he)
  intro F hf
  exact C.right_wing (H.inner hf hi)

lemma no_turn (hi : i ≠ 0) (hx : slopeX i j p q ≠ 0) (hy : slopeY i p q ≠ 0) (n : ℕ) :
    C.count i (n+4) = 0 := by
  rw [C.count_eq]
  apply Submodule.finrank_eq_zero.mpr
  apply eq_bot_iff.mpr
  intro F hf
  have ht := H.empty_both (H.inner hf hi) hx hy (H.wing_line hf)
  exact C.wing_detect _ hf ht

lemma next : TwoPaths.Next (C.count i) (C.turn.count j) := by
  intro m hm hp
  obtain ⟨n,rfl⟩ : ∃ n, m = n+4 := ⟨m-4,by omega⟩
  by_cases hi : i = 0
  · exact Or.inr ⟨H.direct_lift hi,Or.inl (H.direct_bound hi (n+1))⟩
  by_cases hx : slopeX i j p q = 0
  · exact Or.inl (H.self_lift hx)
  by_cases hy : slopeY i p q = 0
  · exact Or.inr ⟨H.other_lift hy,Or.inr (H.shifted hi hy n)⟩
  exact (Nat.ne_of_gt hp (H.no_turn hi hx hy n)).elim

lemma transition_bounds :
    finrank ℂ (C.both i j 2) ≤ 1 ∧ finrank ℂ (C.both i j 3) ≤ 1 ∧
    finrank ℂ (C.both i j 4) = 0 := by
  have hh : TwoPaths.Next (C.turn.count j) (C.count i) := H.flip.next
  obtain ⟨h₄,h₅,h₆⟩ := TwoPaths.bounds H.finite_path H.flip.finite_path H.next hh
  exact ⟨(C.common_bound i j 2).trans h₄,(C.common_bound i j 3).trans h₅,
    Nat.eq_zero_of_le_zero ((C.common_bound i j 4).trans h₆.le)⟩

lemma zero_long (hn : 4 ≤ n) {F : B h z (n+2)} (hf : F ∈ C.both i j n) : F = 0 := by
  have hi := H.inject H.transition_bounds.2.2
  have he := C.O.keep_inj (by decide) hi (by omega : 6 ≤ n+2)
  obtain ⟨G,hx,hy⟩ := H.flexible hf 1 (-1)
  rw [one_smul] at hx
  rw [neg_one_smul] at hy
  have hz : G = 0 := by
    apply he
    rw [C.read_sum,hx,hy,add_neg_cancel,map_zero]
  rw [hz,map_zero] at hx
  exact hx.symm

lemma even_cutoff (hq : q ≠ 0) (hr : r ≠ 0) : ¬ IsFF1DOpenQ h 14 := by
  obtain ⟨h₄,h₅,h₆⟩ := H.transition_bounds
  apply C.even_chain (H.inject h₆) ((H.growth 2).trans (Nat.add_le_add_left h₄ _))
    ((H.growth 3).trans (Nat.add_le_add_left h₅ _))
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3,by omega⟩
  exact H.even hq hr _

end Diagonal


namespace Diagonal
variable (H : Diagonal C i j p q r s) (hq : q = 0)

include H hq

lemma i_ne : i ≠ 0 := fun hi => H.left hi hq
lemma r_ne : r ≠ 0 := H.crossing.resolve_left (not_ne_iff.mpr hq)

lemma absent {F : B h z (n+3)} (hf : F ∈ C.wing i (n+2)) : F = 0 := by
  have hx : slopeX i j p q ≠ 0 := by
    rw [slopeX,hq,zero_mul,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero H.p_ne (H.i_ne hq))
  have hy : slopeY i p q ≠ 0 := by
    rw [slopeY,hq,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero H.p_ne (H.i_ne hq)) (H.i_ne hq))
  exact C.wing_detect _ hf (H.empty_both (H.inner hf (H.i_ne hq)) hx hy (H.wing_line hf))

lemma two_x (F : B h z (n+5)) : C.X _ (C.X _ F) = 0 := by
  have ht := H.left_eq F
  rw [C.test_val,hq,zero_smul,add_zero] at ht
  exact H.absent hq ((C.wing_mem _ _).mpr ⟨⟨C.X _ F,rfl⟩,cancel H.p_ne ht⟩)

omit H hq in
lemma singular_seed (hj : j = 0) :
    ∃ G : B h z 2, C.test i j r s 0 G = 0 ∧ G ≠ 0 := by
  obtain ⟨F,hn,hy⟩ := C.first_X
  obtain ⟨G,hx,hg⟩ := C.two 0 F
  refine ⟨G,?_,fun hh => hn (by rw [← hg,hh,map_zero])⟩
  rw [C.test_val,C.L_val,C.R_val,hx,hg,hy,hj]
  simp

lemma singular_more (hj : j = 0) (F : B h z (n+2)) (he : C.test i j r s n F = 0) :
    ∃ G : B h z (n+3), C.test i j r s (n+1) G = 0 ∧ C.Y _ G = F := by
  let k := -s/(r*i)
  have hk : r*i*k = -s := mul_div_cancel₀ _ (mul_ne_zero (H.r_ne hq) (H.i_ne hq))
  obtain ⟨U,hx,hy⟩ := H.splice 0 (k • F)
  rw [map_zero] at hx
  rw [map_smul] at hy
  have hh : C.joins U F := by
    rw [H.rule,he,C.test_val i j p q,C.L_val,hx,hq]
    simp
  obtain ⟨G,h₁,h₂⟩ := hh
  refine ⟨G,?_,h₂⟩
  rw [C.test_val,C.L_val,C.R_val,h₁,h₂,hx,hy,hj,zero_smul,zero_add,zero_add,
    smul_smul,smul_smul,hk,neg_smul,neg_add_cancel]

lemma j_ne : j ≠ 0 := by
  intro hj
  have ha (n : ℕ) : ∃ G : B h z (n+2), C.test i j r s n G = 0 ∧ G ≠ 0 := by
    induction n with
    | zero => exact singular_seed hj
    | succ n ih =>
      obtain ⟨F,he,hn⟩ := ih
      obtain ⟨G,hg,hy⟩ := H.singular_more hq hj F he
      exact ⟨G,hg,fun hh => hn (by rw [← hy,hh,map_zero])⟩
  obtain ⟨m,hm,h₀⟩ := C.O.distant 2
  obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2,by omega⟩
  obtain ⟨G,_,hn⟩ := ha n
  exact hn (size_zero.mp h₀ G)

/-- The surviving nonzero coefficient sends the middle slice into
both child kernels. The common space is already zero in this degree. -/
lemma mixed_zero (F : B h z (n+8)) (he : C.test i j r s _ F = 0) :
    C.X _ (C.Y _ F) = 0 := by
  have hx := H.two_x hq (n := n+3) F
  have hy := H.right_eq (C.X _ F)
  have hz := H.right_eq (C.Y _ F)
  have hm := H.left_eq (C.Y _ F)
  rw [C.test_val,C.L_val,C.R_val,hx,zero_add] at he
  have ht := congrArg (C.test i j r s (n+4)) he
  simp only [map_add,map_smul,map_zero,hy,hz,smul_zero,zero_add,add_zero] at ht
  have hk := cancel (H.j_ne hq) (cancel H.s_ne ht)
  exact H.zero_long (by omega : 4 ≤ n+4) (H.common _ hm hk)

lemma small_right (F : B h z (n+8)) (he : C.test i j r s _ F = 0) : F = 0 := by
  have hm := H.mixed_zero hq F he
  have ht := H.right_eq F
  rw [C.test_val,C.L_val,hm,map_zero,map_zero,smul_zero,add_zero,smul_zero,zero_add] at ht
  have hy := H.zero_long (by omega : 4 ≤ n+5) (F := C.Y _ F)
    ((C.both_mem _ _ _).mpr ⟨by rw [C.L_val,hm,map_zero,map_zero,smul_zero,zero_add],
      cancel H.s_ne ht⟩)
  have hx := H.two_x hq (n := n+3) F
  simp only [C.test_val,C.L_val,C.R_val,hx,hy,map_zero,smul_zero,add_zero,zero_add] at he
  exact C.detect _ (C.detect _ hx (cancel (H.i_ne hq) (cancel (H.r_ne hq) he))) hy

lemma odd_cutoff : ¬ IsFF1DOpenQ h 14 := by
  apply C.O.cutoff (by decide : 1 ≤ 10) (by decide)
  apply size_zero.mpr
  intro F
  have hx := H.two_x hq (n := 5) F
  have hy := H.small_right hq (n := 0) _ (H.right_eq (C.X _ F))
  exact C.detect F (C.detect _ hx hy) (H.small_right hq (n := 1) _ (H.right_eq F))

omit hq in
lemma cutoff : ¬ IsFF1DOpenQ h 14 := by
  by_cases hx : q = 0
  · exact H.odd_cutoff hx
  by_cases hy : r = 0
  · exact H.flip.odd_cutoff hy
  exact H.even_cutoff hx hy

end Diagonal

theorem all_distinct (h : TwoQuditOp 3) (z : V) : AllDistinct h z :=
  fun _ _ _ _ _ D => D.diagonal.cutoff

end Mixed

lemma Mixed.Distinct.bound {E : Axes z} {c e : V} {i j : ℂ}
    (D : Mixed.Distinct h z E c e i j) : ¬ IsFF1DOpenQ h 14 :=
  D.diagonal.cutoff

theorem off_binary (A : Square h z) (hp : ¬NoPred h) (hs : ¬NoSucc h)
    (he : SimpleOut h z ∨ SimpleIn h z) : ¬ IsFF1DOpenQ h 14 :=
  Mixed.either_distinct A hp hs he (Mixed.all_distinct _ _) (Mixed.all_distinct _ _)


/-- All remaining two-sided charts after the one-sided, extra-product
and mixed tests have been applied. -/
def TwinTest (h : TwoQuditOp 3) : Prop :=
  ∀ z, ∀ E : Axes z, ∀ b c p q, Outer h z E 1 b c p q (p*c) → b ≠ 1 →
    ¬ IsFF1DOpenQ h 14

lemma simple_in_scale (hs : ¬SimpleIn h z) (hr : ray z = ray w) : ¬SimpleIn h w := by
  intro hh
  apply hs
  intro x hx hz
  obtain ⟨k,rfl⟩ := scalar_of_ray hr
  apply hh x hx
  rw [ev_comm,map_smul,ev_comm x z,hz,smul_zero]

lemma twin_reduction (A : Square h z) (hi : ¬SimpleIn h z) (ho : ¬SimpleOut h z)
    (ht : TwinTest h) : ¬ IsFF1DOpenQ h 14 := by
  by_cases he : Extra h z
  · exact extra_product A he
  have H : OnlySquare h z := ⟨A,he⟩
  obtain ⟨a,ha,hz,hb⟩ := branch_out ho
  obtain ⟨w,E,_,hr,he⟩ := normalize_branch H ha hz hb
  have hn := simple_in_scale hi hr
  rcases he with ⟨d,b,c,p,q,r,D,hd⟩ | ⟨c,p,q,r,D⟩
  · have hu := D.unit_of_both hn hd
    subst d
    by_cases hb : b = 1
    · subst b
      exact D.b_one (.inr rfl)
    have hh := D.both hn
    rw [one_mul] at hh
    subst r
    exact ht _ _ _ _ _ _ D hb
  exact Inner.cutoff D (.inr hn)

theorem branched_reduction (A : Square h z) (ha : ¬ (NoPred h ∧ NoSucc h))
    (ht : TwinTest h) : ¬ IsFF1DOpenQ h 14 := by
  by_cases hp : NoPred h
  · exact one_side A hp fun hs => ha ⟨hp,hs⟩
  by_cases hs : NoSucc h
  · exact one_side_either A (.inr ⟨hs,hp⟩)
  by_cases hi : SimpleIn h z
  · exact off_binary A hp hs (.inr hi)
  by_cases ho : SimpleOut h z
  · exact off_binary A hp hs (.inl ho)
  exact twin_reduction A hi ho ht

end
end G10
end QR3
end PU2
