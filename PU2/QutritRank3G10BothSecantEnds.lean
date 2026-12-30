module

public import PU2.QutritRank3G10BothSecantLocal
public import PU2.QutritRank3G10BothSecantCorner
public import PU2.QutritRank3G10BothKernelsBound

@[expose] public section


/-!
# Six dimensions after three deletions and the remaining jump

The two final X cuts annihilate the middle terms. Their action
on the right pair preserves dimension, and the local obstruction
excludes any overlap with the projected left pair. This is the
only use of the choice of pole in the end test.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module
namespace Twin
variable {E : Axes z} {a b c p q r i j g s l : ℂ}

namespace Chart
variable (D : Chart h z E b c p q)
include D

theorem fourth (hp : p+σ b p q ≠ 0) (C : Corner h E c (n+6)) : C.Fourth := by
  apply C.reduce_fourth
  intro u w he
  exact D.projected hp C.yZ (neg_ne_zero.mpr C.nv) (C.left.later w) (C.left'.later w)
    (x := X E c) (y := X E c) he

lemma count_one_way (hp : p+σ b p q ≠ 0)
    (H : Last h (n+11)) (hl : 14 ≤ n+11) (hd : hilb h (n+10) ≤ 2) :
    6 ≤ hilb h (n+8) := by
  obtain ⟨C⟩ := D.corner (n := n+6) H hl hd
  exact C.six (D.fourth hp C)

lemma count_either (H : Last h (n+11)) (hl : 14 ≤ n+11) (hd : hilb h (n+10) ≤ 2) :
    6 ≤ hilb h (n+8) := by
  by_cases hp : p+σ b p q = 0
  · obtain ⟨_,_,_,_,_,D'⟩ := D.reverse (H.before hl)
    rw [← hilb_reverse]
    exact D'.count_one_way (D.choose_pole hp) H.reverse hl ((hilb_reverse _ _).le.trans hd)
  exact D.count_one_way hp H hl hd

theorem last_bound (H : Last h n) (hl : 14 ≤ n) (hd : hilb h (n-1) ≤ 2) :
    6 ≤ hilb h (n-3) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+11 := ⟨n-11,by omega⟩
  exact D.count_either H hl hd

end Chart


/-! ## Counting from the last end

We count from the actual last nonzero degree. The assumption
on the last four differences is conditional, and is discharged
only in the case of two final ones. -/

structure Tail (h : TwoQuditOp 3) (N : ℕ) : Prop where
  base : FinCase h
  last : Last h N
  big : 14 ≤ N
  dim6 : dim h 6 = 0
  bound : hilb h 6 ≤ 14
  stop : NoLaterJump h 7
  split : hilb h (N-1) ≤ 2 → 6 ≤ hilb h (N-3)

namespace Tail
variable {N : ℕ} (T : Tail h N)
include T

lemma add (hn : 6 ≤ n) : diff h n + hilb h (n+1) = hilb h n :=
  diff_add (by decide) T.dim6 hn

lemma pos (hn : 6 ≤ n) (hl : n ≤ N) : 0 < diff h n :=
  diff_positive T.base (by decide) T.dim6 hn (T.last.before hl)

lemma last_add : diff h N = hilb h N := by
  have he := T.add (show 6 ≤ N from le_trans (by decide) T.big)
  rwa [T.last.after (Nat.lt_succ_self N),add_zero] at he

lemma propagate (hn : 7 < n) (he : diff h n = 1) (hm : n ≤ m) (hl : m ≤ N) :
    diff h m = 1 := by
  induction m, hm using Nat.le_induction with
  | base => exact he
  | succ m hm ih =>
    have hh := T.pos (by omega : 6 ≤ m+1) hl
    have hj := T.stop m (hn.trans_le hm)
    exact le_antisymm (le_of_not_gt (fun h₁ => hj ⟨ih (by omega),h₁⟩)) hh

lemma final_run (hn : 7 < n) (he : diff h n = 1) (hm : n ≤ m) (hl : m ≤ N) :
    hilb h m + m = N+1 := by
  have key (j : ℕ) (hj : m ≤ j) (hs : j ≤ N) :
      hilb h m + m = hilb h j + j := by
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      have hh := T.add (by omega : 6 ≤ j)
      rw [T.propagate hn he (by omega : n ≤ j) (by omega)] at hh
      specialize ih (by omega)
      omega
  rw [key N hl le_rfl,← T.last_add,T.propagate hn he (hm.trans hl) le_rfl,add_comm]

lemma before_last (hn : 7 < n) (he : diff h n = 1) (hm : n ≤ N-1) :
    hilb h (N-1) = 2 := by
  have hh := T.final_run hn he hm (by omega)
  omega

lemma six : 6 ≤ hilb h (N-3) := by
  have hb := T.big
  by_cases hd : hilb h (N-1) ≤ 2
  · exact T.split hd
  have hp := T.pos (by omega : 6 ≤ N-3) (by omega)
  have hq := T.pos (by omega : 6 ≤ N-2) (by omega)
  have h₁ := T.add (by omega : 6 ≤ N-3)
  have h₂ := T.add (by omega : 6 ≤ N-2)
  rw [show N-3+1 = N-2 by omega] at h₁
  rw [show N-2+1 = N-1 by omega] at h₂
  have hn : diff h (N-2) ≠ 1 := fun he =>
    hd (T.before_last (by omega : 7 < N-2) he (by omega)).le
  omega

lemma two (hn : 7 < n) (hl : n ≤ N-3) : 2 ≤ diff h n := by
  have hh := T.pos (by omega : 6 ≤ n) (by omega)
  by_contra! he
  have ht := T.final_run hn (by omega) hl (by omega)
  have hs := T.six
  omega

lemma segment (hn : 7 < n) (hm : n ≤ m) (hl : m ≤ N-3) :
    hilb h m + 2 * (m-n) ≤ hilb h n := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hh := T.two (by omega : 7 < m) (by omega)
    have ht := T.add (by omega : 6 ≤ m)
    specialize ih (by omega)
    omega

lemma tail_bound (hn : 7 < n) (hl : n ≤ N-3) : 2 * (N-n) ≤ hilb h n := by
  have ht := T.segment hn hl le_rfl
  have hh := T.six
  omega

lemma last_eq : N = 14 := by
  have hn := T.big
  have ht := T.tail_bound (by decide : 7 < 8) (by omega)
  have ha := T.add (by decide : 6 ≤ 6)
  have hb := T.add (by decide : 6 ≤ 7)
  have h₁ := T.pos (by decide : 6 ≤ 6) (by omega)
  have h₂ := T.pos (by decide : 6 ≤ 7) (by omega)
  have hh := T.bound
  simp only [Nat.reduceAdd] at ha hb
  omega

theorem equalities :
    hilb h 6 = 14 ∧ hilb h 7 = 13 ∧ hilb h 8 = 12 ∧ diff h 6 = 1 ∧ diff h 7 = 1 := by
  have hn := T.big
  have ht := T.tail_bound (by decide : 7 < 8) (by omega)
  have ha := T.add (by decide : 6 ≤ 6)
  have hb := T.add (by decide : 6 ≤ 7)
  have h₁ := T.pos (by decide : 6 ≤ 6) (by omega)
  have h₂ := T.pos (by decide : 6 ≤ 7) (by omega)
  have hh := T.bound
  simp only [Nat.reduceAdd] at ha hb
  omega

lemma jump : Jump h 7 := by
  have hn := T.big
  exact ⟨T.equalities.2.2.2.2,T.two (by decide) (by omega)⟩

lemma values (hn : 8 ≤ n) (hl : n ≤ N-3) : hilb h n = 2 * (N-n) := by
  have ht := T.tail_bound hn hl
  have hh := T.segment (by decide : 7 < 8) hn hl
  have he := T.equalities.2.2.1
  have hm := T.last_eq
  omega

end Tail

/-! ## The numerical conclusion under the fixed-pencil criterion -/

def Blocks (h : TwoQuditOp 3) (a : V) : Prop :=
  ∀ n, 6 ≤ n → Jump h (n+1) → ¬ Fixed (revOp h) a n

lemma Blocks.reverse_at (B : Blocks (revOp h) u) (hn : 6 ≤ n)
    (hj : Jump h (n+1)) : ¬ Fixed h u n := by
  have hh := B n hn ((jump_reverse _ _).mpr hj)
  rwa [twice_rev] at hh

lemma Blocks.stops (B : Blocks h u) (hn : 6 ≤ n) (hf : Fixed (revOp h) u n) :
    NoLaterJump h n := by
  rintro (_|i) hi hj
  · omega
  have he : n ≤ i := Nat.le_of_lt_succ hi
  exact B i (hn.trans he) hj (hf.later (by omega) he)

lemma Blocks.stops_reverse (B : Blocks (revOp h) u) (hn : 6 ≤ n) (hf : Fixed h u n) :
    NoLaterJump h n := by
  have he : Fixed (revOp (revOp h)) u n := by rwa [twice_rev]
  exact fun i hi hj => B.stops hn he i hi ((jump_reverse h i).mpr hj)

/-- The two specified cuts are good at length seven. If either
were already good at six, the pencil criterion would exclude
the jump before using the additional argument at degree five. -/
structure Final (h : TwoQuditOp 3) (a e v : V) : Prop where
  dl : dim h 6 = 0
  dr : dim (revOp h) 6 = 0
  h6 : hilb h 6 = 14
  h7 : hilb h 7 = 13
  h8 : hilb h 8 = 12
  diff6 : diff h 6 = 1
  jump : Jump h 7
  left : KillsAt h e v 7
  right : Fixed (revOp h) a 7
  incoming : ¬ Fixed h e 6
  outgoing : ¬ Fixed (revOp h) a 6

namespace Final
variable {a e v : V} (F : Final h a e v)
include F

lemma left_choice : ∃ l, ev l e = 0 ∧ ev l v ≠ 0 ∧ Function.Injective (cut h 6 l) ∧
    ¬ Function.Injective (cut h 5 l) := by
  obtain ⟨l,he,hv,hd⟩ := F.left
  refine ⟨l,he,hv,LinearMap.ker_eq_bot.mp hd,?_⟩
  exact fun hi => F.incoming ⟨l,he,LinearMap.ker_eq_bot.mpr hi⟩

lemma right_choice : ∃ r, ev r a = 0 ∧ Function.Injective (rightCut h 6 r) ∧
    ¬ Function.Injective (rightCut h 5 r) := by
  obtain ⟨r,ha,hi⟩ := F.right.right
  exact ⟨r,ha,hi,fun hh => F.outgoing ⟨r,ha,right_injective.mp hh⟩⟩

lemma good_left : ∃ l, Function.Injective (cut h 5 l) := by
  obtain ⟨l,hl⟩ := (dim_zero_iff _ _).mp F.dl
  exact ⟨l,LinearMap.ker_eq_bot.mp hl⟩

lemma good_right : ∃ r, Function.Injective (rightCut h 5 r) := by
  obtain ⟨r,hr⟩ := (dim_zero_iff _ _).mp F.dr
  exact ⟨r,right_injective.mpr hr⟩

lemma left_kernel : ∃ l, ev l e = 0 ∧ ev l v ≠ 0 ∧ Function.Injective (cut h 6 l) ∧
    ∃ Φ : GS h 6, Φ ≠ 0 ∧ cut h 5 l Φ = 0 := by
  obtain ⟨l,he,hv,hi,hn⟩ := F.left_choice
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨Φ,hΦ,hΦ'⟩ := hn
  exact ⟨l,he,hv,hi,Φ,hΦ',hΦ⟩

lemma right_kernel : ∃ r, ev r a = 0 ∧ Function.Injective (rightCut h 6 r) ∧
    ∃ Φ : GS h 6, Φ ≠ 0 ∧ rightCut h 5 r Φ = 0 := by
  obtain ⟨r,ha,hi,hn⟩ := F.right_choice
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨Φ,hΦ,hΦ'⟩ := hn
  exact ⟨r,ha,hi,Φ,hΦ',hΦ⟩

end Final

namespace Chart
variable (D : Chart h z E b c p q)
include D

lemma no_later (hf : IsFF1DOpenQ h 14) (B : Blocks h E.a) (B' : Blocks (revOp h) E.b) :
    NoLaterJump h 7 := by
  rcases D.at_seven hf with hx|hy
  · exact B'.stops_reverse (by decide) hx
  exact B.stops (by decide) hy

lemma tail_data (H : Last h n) (hn : 14 ≤ n)
    (B : Blocks h E.a) (B' : Blocks (revOp h) E.b) : Tail h n := by
  have hf := H.before hn
  exact ⟨D.sq.base,H,hn,D.dimensions.2.1,D.six_bound hf,D.no_later hf B B',
    D.last_bound H hn⟩

lemma forced_last (hf : IsFF1DOpenQ h 14) (B : Blocks h E.a) (B' : Blocks (revOp h) E.b) :
    Tail h 14 := by
  obtain ⟨N,H⟩ := D.sq.base.last
  have hn : 14 ≤ N := by
    by_contra! hh
    exact H.dies (isFF1DOpenQ_mono hh hf)
  have T := D.tail_data H hn B B'
  exact T.last_eq ▸ T

lemma forced_values (hf : IsFF1DOpenQ h 14) (B : Blocks h E.a) (B' : Blocks (revOp h) E.b) :
    hilb h 9 = 10 ∧ hilb h 10 = 8 ∧ hilb h 11 = 6 := by
  have H := D.forced_last hf B B'
  exact ⟨H.values (n := 9) (by decide) (by decide),
    H.values (n := 10) (by decide) (by decide),H.values (n := 11) (by decide) (by decide)⟩

theorem final_jump (hf : IsFF1DOpenQ h 14) (B : Blocks h E.a) (B' : Blocks (revOp h) E.b) :
    Final h E.a E.b (Q E b p q) := by
  have H := D.forced_last hf B B'
  have h₁ := B'.reverse_at (n := 6) le_rfl H.jump
  have h₂ := B 6 le_rfl H.jump
  obtain ⟨ha,hb⟩ := ((D.pencils hf).resolve_left h₁).resolve_left h₂
  obtain ⟨h₆,h₇,h₈,hd,_⟩ := H.equalities
  obtain ⟨hl,hr⟩ := D.both_vanish hf
  exact ⟨hl,hr,h₆,h₇,h₈,hd,H.jump,ha,hb,h₁,h₂⟩

end Chart
end Twin

namespace Twin.Final
variable {a e v : V} (F : Final h a e v)

/-- At degree six a tensor killed by the distinguished first cut
cannot lift under a good last cut. The other cuts commute, and
each of the two indicated arrows is injective. -/
lemma outside {l r : V} {Φ : GS h 6}
    (hi : Function.Injective (cut h 6 l)) (hr : Function.Injective (rightCut h 5 r))
    (hn : Φ ≠ 0) (ht : cut h 5 l Φ = 0) : Φ ∉ LinearMap.range (rightCut h 6 r) := by
  rintro ⟨Ψ,rfl⟩
  rw [cuts_commute] at ht
  have hh := hi (show cut h 6 l Ψ = cut h 6 l 0 from hr (by rw [map_zero,map_zero,ht]))
  exact hn (by rw [hh,map_zero])

include F

lemma incompatible {l r : V} (he : ev l e = 0) (hi : Function.Injective (cut h 6 l))
    (hr : Function.Injective (rightCut h 5 r))
    (hh : ∀ Φ, cut h 5 l Φ = 0 → Φ ∈ LinearMap.range (rightCut h 6 r)) : False := by
  apply F.incoming
  refine ⟨l,he,LinearMap.ker_eq_bot.mpr ?_⟩
  rw [injective_iff_map_eq_zero]
  intro Φ ht
  exact of_not_not fun hn => outside hi hr hn ht (hh _ ht)

lemma last_quotient (r : V) (hr : Function.Injective (rightCut h 5 r)) :
    finrank ℂ (LinearMap.range (rightCut h 6 r)) + 1 = finrank ℂ (GS h 6) := by
  rw [LinearMap.finrank_range_of_inj (right_vanish (by decide) hr)]
  exact (show hilb h 7 + 1 = hilb h 6 by rw [F.h6,F.h7])

end Twin.Final

/-- The first cut has the same codimension as the last one. -/
lemma Twin.Final.head_quotient {a e v : V} (F : Twin.Final h a e v)
    (l : V) (hl : Function.Injective (cut h 6 l)) :
    finrank ℂ (LinearMap.range (cut h 6 l)) + 1 = finrank ℂ (GS h 6) := by
  rw [LinearMap.finrank_range_of_inj hl]
  exact (show hilb h 7 + 1 = hilb h 6 by rw [F.h6,F.h7])

end
end G10
end QR3
end PU2
