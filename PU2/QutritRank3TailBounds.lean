module

public import PU2.QutritRank3EndTest

@[expose] public section


/-!
# Counting with a bound on incoming paths

The tests are separated from the geometry of product paths. A branch
of incoming height at most five allows no jump after degree twelve when
the first restriction vanishes at six. The estimates include equality
at the longest allowed length and at the last possible degree in the
absence of either type of plane.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

variable {N k : ℕ}

/-- Every path ending at a branching vertex has at most k edges. -/
def HeightBound (h : TwoQuditOp 3) (k : ℕ) : Prop :=
  ∀ x : V, x ≠ 0 → Branches h x → ¬ Starts (revOp h) (k+1) x

lemma HeightBound.later (H : HeightBound h k) (hle : k ≤ n) : HeightBound h n :=
  fun x hx hb hs => H x hx hb (starts_mono (by omega) hs)

lemma height_zero (hs : NoSucc h) : HeightBound h 0 :=
  fun x hx hb => ((by decide : ¬ 2 ≤ 1) (le_trans hb (hs x hx))).elim

theorem HeightBound.no_later (H : HeightBound h k) (hp : NoPred h)
    (hm : 2 ≤ m) (hd : dim h m = 0) : NoLaterJump h (m+k+1) := by
  intro i hi J
  obtain ⟨x,hx,hb,ht⟩ := J.incoming hp hm hd (by omega)
  exact H x hx hb (starts_mono (by omega) ht)

lemma Nine.no_later (F : Nine h) (hp : NoPred h) (B : HeightBound h 5) :
    NoLaterJump h 12 := B.no_later hp (by decide : 2 ≤ 6) (F.bounds hp).d6

lemma Nine.count (F : Nine h) (hp : NoPred h) (H : Last h N) (G : EndGuard h N)
    (hk : 6 ≤ k) (hle : k+3 ≤ N) (hj : NoLaterJump h k) :
    TailCount h 6 k N :=
  ⟨F.toFinCase,by decide,(F.bounds hp).d6,hk,hle,H,G,hj⟩

lemma Nine.last_bound (F : Nine h) (hp : NoPred h) (H : Last h N) (G : EndGuard h N)
    (hk : 6 ≤ k) (hle : k+3 ≤ N) (hj : NoLaterJump h k) : 2*N ≤ 18+k := by
  have he := (F.count hp H G hk hle hj).lower
  have hu := (F.bounds hp).g6
  omega

lemma Nine.must_jump (F : Nine h) (hp : NoPred h) (H : Last h N) (G : EndGuard h N)
    (hk : 6 ≤ k) (hle : k+3 ≤ N) (hc : 18+k < 2*N) : ∃ i, k < i ∧ Jump h i := by
  by_contra! he
  exact hc.not_ge (F.last_bound hp H G hk hle he)

theorem Nine.thirteen_of_guard (F : Nine h) (hp : NoPred h) (hs : NoSucc h)
    (H : Last h N) (G : EndGuard h N) : N ≤ 12 := by
  by_contra! he
  have hu := F.last_bound hp H G le_rfl (by omega)
    (no_later_of_no_succ hs (by decide) (F.bounds hp).d6)
  omega

theorem Nine.thirteen_of_no_path (F : Nine h) (hp : NoPred h) (hs : NoSucc h)
    (P : NoPath h 13) : ¬ IsFF1DOpenQ h 13 := by
  intro hf
  obtain ⟨N,hl,H⟩ := F.toFinCase.last_ge hf
  have he := F.thirteen_of_guard hp hs H (guard_of_no_path H hp (by omega) (P.later hl))
  omega

theorem Nine.sixteen_of_guard (F : Nine h) (hp : NoPred h) (B : HeightBound h 5)
    (H : Last h N) (G : EndGuard h N) : N ≤ 15 := by
  by_contra! he
  have hu := F.last_bound hp H G (by decide : 6 ≤ 12) (by omega) (F.no_later hp B)
  omega

theorem Nine.sixteen_of_paths (F : Nine h) (hp : NoPred h) (B : HeightBound h 5)
    (P : NoPath h 16) : ¬ IsFF1DOpenQ h 16 := by
  intro hf
  obtain ⟨N,hl,H⟩ := F.toFinCase.last_ge hf
  have he := F.sixteen_of_guard hp B H (guard_of_no_path H hp (by omega) (P.later hl))
  omega

/-- Survival at fourteen needs an incoming path of at least three edges. -/
theorem Nine.must_enter (F : Nine h) (hp : NoPred h) (H : Last h N) (G : EndGuard h N)
    (hn : 14 ≤ N) :
    ∃ a : V, a ≠ 0 ∧ Branches h a ∧ Starts (revOp h) 3 a := by
  obtain ⟨i,hi,J⟩ := F.must_jump hp H G (by decide : 6 ≤ 9) (by omega) (by omega)
  obtain ⟨a,ha,hb,hs⟩ := J.incoming hp (by decide) (F.bounds hp).d6 (by omega)
  exact ⟨a,ha,hb,starts_mono (by omega) hs⟩

theorem Nine.near_top (F : Nine h) (hp : NoPred h) (B : HeightBound h 5)
    (H : Last h 15) (G : EndGuard h 15) :
    Jump h 12 ∧ ∃ a : V, a ≠ 0 ∧ Branches h a ∧ Starts (revOp h) 5 a := by
  obtain ⟨i,hi,J⟩ := F.must_jump hp H G (by decide : 6 ≤ 11) (by decide) (by decide)
  have hl : i ≤ 12 := le_of_not_gt fun he => F.no_later hp B i he J
  obtain rfl : i = 12 := by omega
  exact ⟨J,J.incoming hp (by decide) (F.bounds hp).d6 (by decide)⟩

lemma Nine.equal_cost (F : Nine h) (hp : NoPred h) (T : TailCount h 6 k N)
    (he : 2*N = 18+k) :
    hilb h 6 = 12 ∧
    (∀ i, 6 ≤ i → i ≤ k+1 → hilb h i = 18-i) ∧
    (∀ j, k < j → j ≤ N → hilb h j = 2 * (N-j) + 1) := by
  have M := F.bounds hp
  have ho := T.order
  have hl := T.late
  have ht := M.tail F.toFinCase (by omega : 6 ≤ k+1)
  have hh := T.cost.1
  have hd := M.g6
  have hm := T.lower
  have ha : hilb h (k+1) = 18 - (k+1) := by omega
  refine ⟨by omega,?_,(T.sharp (by omega)).2⟩
  intro i hi hi'
  have hb := M.tail F.toFinCase hi
  have hc := hilb_tail F.toFinCase (by omega : 2 ≤ i) (M.later hi) hi'
    (T.last.before (by omega))
  omega


/-- At death length sixteen the preceding ten differences are
1,1,1,1,1,1,1,2,2,1. The same count pins down the early profile. -/
theorem Nine.last_fifteen (F : Nine h) (hp : NoPred h) (B : HeightBound h 5)
    (H : Last h 15) (G : EndGuard h 15) :
    hilb h 4 = 11 ∧ hilb h 5 = 12 ∧ hilb h 6 = 12 ∧
    dim h 4 = 2 ∧ dim h 5 = 1 ∧
    (∀ i, 6 ≤ i → i ≤ 12 → diff h i = 1) ∧
    diff h 13 = 2 ∧ diff h 14 = 2 ∧ diff h 15 = 1 ∧
    ∃ a : V, a ≠ 0 ∧ Branches h a ∧ Starts (revOp h) 5 a := by
  have T := F.count hp H G (by decide : 6 ≤ 12) (by decide) (F.no_later hp B)
  obtain ⟨h₆,hf,hg⟩ := F.equal_cost hp T (by decide)
  obtain ⟨a,b,c,d,e⟩ := (F.bounds hp).saturated F h₆.ge
  have g₁ := hg 13 (by decide) (by decide)
  have g₂ := hg 14 (by decide) (by decide)
  have g₃ := hg 15 (by decide) (by decide)
  have g₄ := H.after (by decide : 15 < 16)
  refine ⟨a,b,c,d,e,?_,?_,?_,?_,(F.near_top hp B H G).2⟩
  · intro i hi hi'
    rw [diff,hf i hi (by omega),hf (i+1) (by omega) (by omega)]
    omega
  · rw [diff,g₁,show 13+1 = 14 by decide,g₂]
  · rw [diff,g₂,show 14+1 = 15 by decide,g₃]
  · rw [diff,g₃,show 15+1 = 16 by decide,g₄]

/-- At death length thirteen in the unbranched case, the only
difference list starting at six is 1,2,2,2,2,2,1. -/
theorem Nine.last_twelve (F : Nine h) (hp : NoPred h) (hs : NoSucc h)
    (H : Last h 12) (G : EndGuard h 12) :
    hilb h 4 = 11 ∧ hilb h 5 = 12 ∧ hilb h 6 = 12 ∧
    dim h 4 = 2 ∧ dim h 5 = 1 ∧ dim h 6 = 0 ∧
    diff h 6 = 1 ∧ (∀ i, 7 ≤ i → i ≤ 11 → diff h i = 2) ∧ diff h 12 = 1 := by
  have M := F.bounds hp
  have T := F.count hp H G le_rfl (by decide) (no_later_of_no_succ hs (by decide) M.d6)
  obtain ⟨h₆,_,hg⟩ := F.equal_cost hp T (by decide)
  obtain ⟨a,b,c,d,e⟩ := M.saturated F h₆.ge
  refine ⟨a,b,c,d,e,M.d6,?_,?_,?_⟩
  · rw [diff,c,hg (6+1) (by decide) (by decide)]
  · intro i hi hi'
    rw [diff,hg i (by omega) (by omega),hg (i+1) (by omega) (by omega)]
    omega
  · rw [diff,hg 12 (by decide) (by decide),H.after (by decide)]

lemma Nine.five_guard (F : Nine h) (hp : NoPred h) (hs : NoSucc h)
    (H : Last h N) (G : EndGuard h N) (hn : 12 ≤ N) : dim h 5 ≠ 0 := by
  intro he
  have hs' := (tail_obstruction F.toFinCase H G hs (by decide : 2 ≤ 5) he (by omega)).1
  have h₅ := (F.bounds hp).early he
  omega

/-- The test using a single vanishing restriction at any eligible
degree. The geometric input can be from either orientation. -/
theorem cutoff_test (F : FinCase h) (hs : NoSucc h)
    (hm : 2 ≤ m) (hd : dim h m = 0) (hle : m+3 ≤ n) (hl : 8 ≤ n)
    (hp : NoPath (revOp h) n)
    (ht : hilb h m < 2 * (n-m) ∨ hilb h (m+1) ≤ 2 * (n-m) - 2) :
    ¬ IsFF1DOpenQ h n := by
  intro hf
  obtain ⟨N,hN,H⟩ := F.last_ge hf
  have G := guard_reverse.mp (guard_of_no_path H.reverse ((noPred_rev h).mpr hs)
    (hl.trans hN) (hp.later hN))
  obtain ⟨a,b⟩ := tail_obstruction F H G hs hm hd (hle.trans hN)
  omega

end
end QR3
end PU2
