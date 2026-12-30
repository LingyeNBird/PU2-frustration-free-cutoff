module

public import PU2.QutritRank3G9PencilMinimum
public import PU2.QutritRank3G9BranchPaths

@[expose] public section


/-!
# The last three dimensions

The incoming transition at a jump lands on the unique branching
source. If its domain still has a detected transition from the
previous level, that gives a predecessor, impossible at height zero.

The sixth dimension allows three excess units. There must be a unit
drop between indices eight and twelve inclusive. From that point the
drops remain one all the way to the last nonzero space.
-/
namespace PU2.QR3.G9
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {a b u v w x y z t : V} {m n : ℕ}

open Forms

variable {q r : Pol} {N k : ℕ}

lemma tail_predecessor (T : TailAt h (n+1) z x) (hn : 2 ≤ n) (hz : D h n z = ⊥) :
    HasPred h x := by
  obtain ⟨hx,u,hu,hh⟩ := T
  obtain ⟨i,hi⟩ := step_some (by omega) (D_vanish_step h hn hz) hu
  obtain ⟨f,hf⟩ := expose_some (by omega) hz hi
  exact ⟨_,hf,TailAt.column ⟨hx,u,hu,hh⟩ hh i f⟩

lemma Arc.tail_at (C : Arc h a q) (J : Jump h (n+1)) (hn : 2 ≤ n) (hz : D h n z = ⊥) :
    TailAt h n z a := by
  obtain ⟨u,hu,_,_⟩ := one_row hn hz J.1
  refine ⟨C.fan.nz,u,hu,?_⟩
  intro g
  by_cases he : expose h n z g u = 0
  · rw [he]
    exact Submodule.zero_mem _
  have hr := C.unique he (J.2.trans (one_rank hn hz J.1 g u))
  exact (ray_le_iff _ _).mp hr.le

theorem Arc.no_late_jump (C : Arc h a q) (H : Initial h) (hm : 2 ≤ m) (hd : dim h m = 0) :
    NoLaterJump h (m+1) := by
  intro i hi J
  obtain ⟨n,rfl⟩ : ∃ n, i = n+2 := ⟨i-2,by omega⟩
  have hn : m ≤ n := by omega
  obtain ⟨z,hz⟩ := (dim_zero_iff h n).mp (dim_zero_of_le _ hm hn hd)
  have ht := C.tail_at J (by omega) (D_vanish_step h (hm.trans hn) hz)
  exact H a C.fan.nz C.fan.rank.ge (tail_predecessor ht (hm.trans hn) hz)

structure ShortTail (h : TwoQuditOp 3) (N : ℕ) : Prop where
  frame : MBounds h
  last : Last h N
  late : 14 ≤ N
  jump : NoLaterJump h 7

namespace ShortTail
variable (T : ShortTail h N) (F : FinCase h)

include T in
lemma add (hi : 6 ≤ n) : diff h n + hilb h (n+1) = hilb h n :=
  diff_add (by decide) T.frame.d6 hi

include T F in
lemma positive (hi : 6 ≤ n) (hn : n ≤ N) : 0 < diff h n :=
  diff_positive F (by decide) T.frame.d6 hi (T.last.before hn)

include T F in
lemma forward (hi : 8 ≤ k) (hk : diff h k = 1) (hle : k ≤ n) (hn : n ≤ N) :
    diff h n = 1 := by
  induction n, hle using Nat.le_induction with
  | base => exact hk
  | succ n hle ih =>
    have ho := T.jump n (by omega)
    exact le_antisymm (le_of_not_gt (fun hgt => ho ⟨ih (by omega),hgt⟩))
      (T.positive F (by omega) hn)

include T F in
lemma must_drop : ∃ j, 8 ≤ j ∧ j ≤ 12 ∧ diff h j = 1 := by
  by_contra hh
  have hL := T.late
  have hl (i : ℕ) (hi : 8 ≤ i) (hj : i ≤ 12) : 2 ≤ diff h i := by
    have hp := T.positive F (by omega : 6 ≤ i) (by omega)
    exact Nat.lt_of_le_of_ne hp (fun he => hh ⟨i,hi,hj,he.symm⟩)
  have grow (i : ℕ) (hi : 8 ≤ i) (hj : i ≤ 12) :
      2 + hilb h (i+1) ≤ hilb h i :=
    (Nat.add_le_add_right (hl i hi hj) _).trans_eq (T.add (by omega))
  have high := T.frame.tail F (by decide : 6 ≤ 8)
  have low := hilb_positive.mpr (T.last.before (by omega : 13 ≤ N))
  have h₈ := grow 8 (by decide) (by decide)
  have h₉ := grow 9 (by decide) (by decide)
  have h₁₀ := grow 10 (by decide) (by decide)
  have h₁₁ := grow 11 (by decide) (by decide)
  have h₁₂ := grow 12 (by decide) (by decide)
  simp only [Nat.reduceAdd] at h₈ h₉ h₁₀ h₁₁ h₁₂
  omega

end ShortTail

theorem last_three (T : ShortTail h N) (F : FinCase h) :
    hilb h N = 1 ∧ hilb h (N-1) = 2 ∧ hilb h (N-2) = 3 := by
  have hN := T.late
  obtain ⟨k,hk,hk',he⟩ := T.must_drop F
  have e := T.add (by omega : 6 ≤ N)
  rw [T.last.after (by omega),T.forward F hk he (by omega) le_rfl] at e
  have f := T.add (by omega : 6 ≤ N-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N),T.forward F hk he (by omega) (by omega)] at f
  have g := T.add (by omega : 6 ≤ N-2)
  rw [show N-2+1 = N-1 by omega,T.forward F hk he (by omega) (by omega)] at g
  omega

theorem free_tail (F : Nine h) (H : Initial h) (K : Initial (revOp h)) (P : NoProducts h)
    (C : Arc h a q) (B : Arc (revOp h) b r) (L : Last h N) (hn : 14 ≤ N) :
    hilb h (N-1) = 2 ∧ hilb h (N-2) = 3 := by
  have M := pencil_bounds F K P C B
  have T : ShortTail h N := ⟨M,L,hn,C.no_late_jump H (by decide) M.d6⟩
  exact (last_three T F.toFinCase).2

end
end PU2.QR3.G9
