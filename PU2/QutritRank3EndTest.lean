module

public import PU2.QutritRank3Jump

@[expose] public section


/-!
# The end test and counting after the last possible jump

At the last nonzero degree N, dimensions at most two and five at
N-1 and N-2 force a product path if predecessors are unique. Indeed
nested end spans would give a single smaller kernel of dimension at
most five, excluded by the rank-four cutoff. With no nesting both ends
split and the predecessor condition propagates a split all the way.

If no such path occurs, each difference strictly after the last
allowed jump is at least two until the last two positions. The final
three differences together cost at least five. This gives the tail
inequality even when the final two differences are both one.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}
open QEnd

variable {N k : ℕ}

def NoPath (h : TwoQuditOp 3) (n : ℕ) : Prop := ∀ _ : QBranch.Path h n, False

lemma NoPath.later (H : NoPath h n) (hle : n ≤ N) : NoPath h N := fun p => H (p.take n hle)

def EndGuard (h : TwoQuditOp 3) (N : ℕ) : Prop :=
  hilb h (N-1) ≤ 2 → 6 ≤ hilb h (N-2)

lemma guard_reverse : EndGuard (revOp h) N ↔ EndGuard h N := by
  rw [EndGuard,EndGuard,hilb_reverse,hilb_reverse]

lemma ff_nested_five {ψ : QState 3 (Fin (n+2))}
    (hψ : ψ ∈ GroundSpace1DOpenQ h (n+2)) (hn : ψ ≠ 0)
    (hs : QEnd.F ψ ≤ B ψ ∨ B ψ ≤ QEnd.F ψ) (hl : 6 ≤ n) (hd : hilb h n ≤ 5) :
    ∀ L, IsFF1DOpenQ h L := by
  obtain ⟨g,hg,hk,hf⟩ := nested_kernel hψ hn hs
  have h₁ := hk.trans hd
  have h₂ := finrank_opKerQ_add_rowSpaceQ g
  have hr : 4 ≤ Module.finrank ℂ (rowSpaceQ g) := by omega
  have hall := qutrit_rank_ge_four_1d_open_cutoff_upper g hr (isFF1DOpenQ_mono (by omega) hf)
  exact fun L => isFF1DOpenQ_of_opKerQ_le hg (hall L)

/-- A direct variant of the split end argument at the five-dimensional
kernel threshold. -/
theorem path_of_small_tail (hp : NoPred h) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hl : 8 ≤ N) (hf : IsFF1DOpenQ h N)
    (h₂ : hilb h (N-1) ≤ 2) (h₅ : hilb h (N-2) ≤ 5) : Nonempty (QBranch.Path h N) := by
  obtain ⟨n,rfl⟩ : ∃ n, N = n+2 := ⟨N-2,by omega⟩
  obtain ⟨ψ,hne,hψ⟩ := hf
  rw [Nat.add_sub_cancel] at h₅
  rw [show n+2-1 = n+1 by omega] at h₂
  have hh := split_of_no_nesting hψ h₂ (fun hs => hn (ff_nested_five hψ hne hs (by omega) h₅))
  obtain ⟨s,hs⟩ := exists_nonzero_config hne
  exact ⟨pathOfSplit hp hψ hs hh.2⟩

theorem guard_of_no_path (H : Last h N) (hp : NoPred h) (hl : 8 ≤ N)
    (hn : NoPath h N) : EndGuard h N := by
  intro h₂
  by_contra! h₅
  obtain ⟨p⟩ := path_of_small_tail hp H.finite hl H.alive h₂ (by omega)
  exact hn p

/-- No interior jumps strictly beyond k. -/
def NoLaterJump (h : TwoQuditOp 3) (k : ℕ) : Prop := ∀ i, k < i → ¬ Jump h i

lemma no_later_of_no_succ (hs : NoSucc h) (hm : 2 ≤ m) (hd : dim h m = 0) :
    NoLaterJump h m := by
  intro i hi J
  exact (by decide : ¬ 2 ≤ 1) (J.2.trans (no_jump hs hm hd hi J.1))

lemma later_of_jump (J : Jump h k) (F : FinCase h) (hp : NoPred h)
    (hm : 2 ≤ m) (hd : dim h m = 0) (hk : m < k) : NoLaterJump h k :=
  fun _ hle I => I.unique F hp hm hd hk hle J

structure TailCount (h : TwoQuditOp 3) (m k N : ℕ) : Prop where
  finite : FinCase h
  start : 2 ≤ m
  vanish : dim h m = 0
  order : m ≤ k
  late : k + 3 ≤ N
  last : Last h N
  guard : EndGuard h N
  jump : NoLaterJump h k

namespace TailCount
variable (T : TailCount h m k N)

include T

lemma add (hi : m ≤ n) : diff h n + hilb h (n+1) = hilb h n :=
  diff_add T.start T.vanish hi

lemma pos (hi : m ≤ n) (hn : n ≤ N) : 0 < diff h n :=
  diff_positive T.finite T.start T.vanish hi (T.last.before hn)

lemma propagate (hi : k < n) (he : diff h n = 1) {j : ℕ} (hj : n ≤ j) (hl : j ≤ N) :
    diff h j = 1 := by
  induction j, hj using Nat.le_induction with
  | base => exact he
  | succ j hj ih =>
    have hn := T.jump j (hi.trans_le hj)
    have hp := T.pos (T.order.trans (by omega : k ≤ j+1)) hl
    specialize ih (by omega)
    exact le_antisymm (le_of_not_gt (fun ht => hn ⟨ih,ht⟩)) hp

lemma last_pos : 1 ≤ hilb h N := hilb_positive.mpr T.last.alive

lemma penultimate : 2 ≤ hilb h (N-1) := by
  have ho := T.order
  have hl := T.late
  have h₁ := T.last_pos
  have h₂ := T.pos (by omega : m ≤ N-1) (by omega)
  have h₃ := T.add (by omega : m ≤ N-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at h₃
  omega


lemma not_both_one (h₁ : diff h (N-1) = 1) (h₂ : diff h (N-2) = 1)
    (h₃ : diff h N = 1) : False := by
  have ho := T.order
  have hl := T.late
  have e := T.add (by omega : m ≤ N)
  rw [T.last.after (by omega),h₃] at e
  have f := T.add (by omega : m ≤ N-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N),h₁] at f
  have g := T.add (by omega : m ≤ N-2)
  rw [show N-2+1 = N-1 by omega,h₂] at g
  have hh := T.guard (by omega)
  omega

lemma two (hi : k < n) (hn : n ≤ N-2) : 2 ≤ diff h n := by
  have hl := T.late
  have hp := T.pos (T.order.trans hi.le) (by omega)
  by_contra! hu
  have he : diff h n = 1 := by omega
  exact T.not_both_one (T.propagate hi he (by omega) (by omega))
    (T.propagate hi he hn (by omega)) (T.propagate hi he (by omega) le_rfl)

lemma five : 5 ≤ hilb h (N-2) := by
  have hl := T.late
  have ho := T.order
  have hd := T.two (by omega : k < N-2) le_rfl
  have he := T.add (by omega : m ≤ N-2)
  rw [show N-2+1 = N-1 by omega] at he
  by_cases h₂ : hilb h (N-1) ≤ 2
  · exact le_trans (by decide) (T.guard h₂)
  omega

lemma segment {j : ℕ} (hi : k < n) (hj : n ≤ j) (hl : j ≤ N-2) :
    hilb h j + 2 * (j-n) ≤ hilb h n := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have h₁ := T.two (by omega : k < j) (by omega)
    have h₂ := T.add (T.order.trans (by omega : k ≤ j))
    specialize ih (by omega)
    omega

lemma bound (hi : k < n) (hn : n ≤ N-2) : 2 * (N-n) + 1 ≤ hilb h n := by
  have he := T.segment hi hn le_rfl
  have hl := T.late
  have hh := T.five
  omega

theorem cost : 2 * (N-k) ≤ hilb h (k+1) + 1 ∧ 2 * (N-k) ≤ hilb h k := by
  have hl := T.late
  have he := T.bound (show k < k+1 by omega) (by omega)
  have h₀ := T.add T.order
  have h₁ := T.pos T.order (by omega)
  omega

/-- Equality in the count pins down the entire suffix. -/
theorem sharp (he : hilb h (k+1) + 1 ≤ 2 * (N-k)) :
    hilb h N = 1 ∧ ∀ j, k < j → j ≤ N → hilb h j = 2 * (N-j) + 1 := by
  have hl := T.late
  have ho := T.order
  have hull (j : ℕ) (hj : k < j) (hj' : j ≤ N-2) : hilb h j = 2 * (N-j) + 1 := by
    have hu := T.segment (show k < k+1 by omega) hj hj'
    have hd := T.bound hj hj'
    omega
  have h₅ := hull (N-2) (by omega) le_rfl
  have h₂ := T.two (by omega : k < N-2) le_rfl
  have h₃ := T.add (by omega : m ≤ N-2)
  rw [show N-2+1 = N-1 by omega] at h₃
  have hg : hilb h (N-1) = 3 := by
    by_cases hle : hilb h (N-1) ≤ 2
    · have := T.guard hle
      omega
    omega
  have h₁ := T.pos (by omega : m ≤ N-1) (by omega)
  have hu := T.add (by omega : m ≤ N-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at hu
  have ha : hilb h N = 1 := by
    have he' := T.last_pos
    by_contra hh
    have hn := T.propagate (by omega : k < N-1) (by omega) (by omega : N-1 ≤ N) le_rfl
    have hb := T.add (by omega : m ≤ N)
    rw [T.last.after (by omega)] at hb
    omega
  refine ⟨ha,?_⟩
  intro j hj hj'
  by_cases hle : j ≤ N-2
  · exact hull j hj hle
  rcases eq_or_ne j N with rfl | hne
  · omega
  rw [show j = N-1 by omega,hg]
  omega

lemma lower : 2 * N ≤ hilb h m + m + k := by
  have he := T.cost.2
  have h₁ := T.order
  have h₂ := hilb_tail T.finite T.start T.vanish T.order
    (T.last.before (by have := T.late; omega))
  omega


end TailCount

/-- The no-jump sufficiency test in either form of the tail bound. -/
theorem tail_obstruction (F : FinCase h) (H : Last h N) (G : EndGuard h N)
    (hs : NoSucc h) (hm : 2 ≤ m) (hd : dim h m = 0) (hle : m+3 ≤ N) :
    2 * (N-m) ≤ hilb h m ∧ 2 * (N-m) ≤ hilb h (m+1) + 1 :=
  (TailCount.mk F hm hd le_rfl hle H G (no_later_of_no_succ hs hm hd)).cost.symm

end
end QR3
end PU2
