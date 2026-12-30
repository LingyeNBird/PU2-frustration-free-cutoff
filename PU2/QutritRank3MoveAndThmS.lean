module

public import PU2.QutritRank3SquarePaths
public import PU2.QutritRank3ThmS
public import PU2.QutritRank3Branching

@[expose] public section


/-!
# Open qutrit chains with three independent relations

This file brings together Theorems M, S and T, the jump location
and the examples. All upper implications use the original operator
with no positivity assumption.

* At cubic dimension nine, unique predecessors suffice for the
  sixteen-site test. Unique predecessors and successors together
  suffice for thirteen. Both conclusions apply after reversal.
* The numerical tests with an early vanishing restriction have
  thresholds twelve and fourteen, respectively.
* The last theorem lists necessary conditions for finite survival at
  fourteen. In the nine stratum it isolates branches on both sides
  or a branch with an incoming path of at least three edges. In
  the ten stratum it records the square and the Hilbert estimates.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

/-- A violation at fourteen costs one more than a tail of unit drops. -/
lemma Nine.six_lower (F : Nine h) (hp : NoPred h) (hf : IsFF1DOpenQ h 14) :
    10 ≤ hilb h 6 := by
  have M := F.bounds hp
  have h₁ := hilb_tail F.toFinCase (by decide) M.d6 (by decide : 6 ≤ 13)
    (isFF1DOpenQ_mono (by decide) hf)
  have h₂ := hilb_tail F.toFinCase (by decide) M.d6 (by decide : 6 ≤ 12)
    (isFF1DOpenQ_mono (by decide) hf)
  by_contra! he
  obtain ⟨p⟩ := path_of_small_tail hp F.finite (by decide) hf
    (by change hilb h 13 ≤ 2; omega) (by change hilb h 12 ≤ 5; omega)
  exact F.toFinCase.no_path_fourteen hp p

lemma Nine.last_at_most (F : Nine h) (hp : NoPred h) (H : Last h n) : n ≤ 15 :=
  Nat.le_of_not_gt fun he => F.sixteen hp (H.before he)

lemma Nine.sixteen_rev (F : Nine h) (hs : NoSucc h) : ¬ IsFF1DOpenQ h 16 :=
  fun hf => F.reverse.sixteen ((noPred_rev h).mpr hs) ((isFF1DOpenQ_revOp_iff _ _).mpr hf)

lemma Nine.one_sided (F : Nine h) (he : NoPred h ∨ NoSucc h) : ¬ IsFF1DOpenQ h 16 :=
  he.elim F.sixteen F.sixteen_rev

/-- Necessary conditions in the unique-predecessor orientation. -/
structure LongNine (h : TwoQuditOp 3) : Prop where
  unique : NoPred h
  bounds : MBounds h
  sixth : 10 ≤ hilb h 6
  low : ∃ x, x ≠ 0 ∧ Branches h x ∧ Starts (revOp h) 3 x
  high : HeightBound h 5
  end_test : ¬ IsFF1DOpenQ h 16

theorem Nine.long (F : Nine h) (hp : NoPred h) (hf : IsFF1DOpenQ h 14) : LongNine h :=
  ⟨hp,F.bounds hp,F.six_lower hp hf,F.height_three hp hf,F.height hp,F.sixteen hp⟩

lemma Nine.long_cases (F : Nine h) (hf : IsFF1DOpenQ h 14) :
    (¬ NoPred h ∧ ¬ NoSucc h) ∨ LongNine h ∨ LongNine (revOp h) := by
  by_cases hp : NoPred h
  · exact Or.inr (Or.inl (F.long hp hf))
  by_cases hs : NoSucc h
  · exact Or.inr (Or.inr (F.reverse.long ((noPred_rev h).mpr hs)
      ((isFF1DOpenQ_revOp_iff _ _).mpr hf)))
  exact Or.inl ⟨hp,hs⟩

lemma LongNine.branch_unique (H : LongNine h) (hx : x ≠ 0)
    (hb : Branches h x) (hy : y ≠ 0) (hc : Branches h y) : ray y = ray x :=
  ray_of_mem hy (Submodule.mem_span_singleton.mpr (only_one_successor_branch H.unique hx hb hc))

lemma LongNine.not_simple (H : LongNine h) : ¬ NoSucc h := by
  obtain ⟨x,hx,hb,_⟩ := H.low
  exact fun hs => (by decide : ¬ 2 ≤ 1) (le_trans hb (hs x hx))

/-- The square conditions also include the exact restricted dimension
in at least one orientation. -/
structure LongTen (h : TwoQuditOp 3) (z : V) : Prop where
  square : Square h z
  bounds : SquareBounds h
  side : Module.finrank ℂ (D h 4 z) = 8 ∨ Module.finrank ℂ (D (revOp h) 4 z) = 8
  necessary : ∀ m, 2 ≤ m → m+3 ≤ 14 → NoSucc h → dim h m = 0 →
    2 * (14-m) ≤ hilb h m ∧ 2 * (14-m) - 1 ≤ hilb h (m+1)

lemma Square.long (A : Square h z) (hf : IsFF1DOpenQ h 14) : LongTen h z := by
  refine ⟨A,A.bounds,A.exact_side,?_⟩
  intro i hi hle hs hd
  have hn := mt (A.base.test_fourteen hs hi hd hle) (not_not.mpr hf)
  omega

end
end QR3

open QBranch QBoundary QR3

/-- Theorem T, in the orientation with unique predecessors. The last
two clauses are necessary conditions for reaching fourteen and fifteen,
not existence assertions. -/
theorem qutrit_rank_three_theorem_T (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 6)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 9)
    (hp : NoPred h) (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    HeightBound h 5 ∧ NoPath h 12 ∧ ¬ IsFF1DOpenQ h 16 ∧
    (NoSucc h → ¬ IsFF1DOpenQ h 13) ∧
    (IsFF1DOpenQ h 14 → 10 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 6) ∧
      ∃ x, x ≠ 0 ∧ Branches h x ∧ Starts (revOp h) 3 x) ∧
    (IsFF1DOpenQ h 15 → Jump h 12 ∧
      ∃ x, x ≠ 0 ∧ Branches h x ∧ Starts (revOp h) 5 x) := by
  let F : Nine h := ⟨⟨hk,hn⟩,hg⟩
  exact ⟨F.height hp,F.no_path_twelve hp,F.sixteen hp,F.thirteen hp,
    fun hf => ⟨F.six_lower hp hf,F.height_three hp hf⟩,F.height_five hp⟩

theorem qutrit_rank_three_nine_cutoff_thirteen (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 6)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 9)
    (hp : NoPred h) (hs : NoSucc h) (hf : IsFF1DOpenQ h 13) : ∀ L, IsFF1DOpenQ h L :=
  qutrit_rank_three_nine_unbranched_cutoff_thirteen h hk hg hp hs hf

/-- One side free of branching planes is enough. This includes the
case of exactly one branching side, in either orientation. -/
theorem qutrit_rank_three_nine_one_sided_cutoff_sixteen (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 6)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 9)
    (he : NoPred h ∨ NoSucc h) (hf : IsFF1DOpenQ h 16) : ∀ L, IsFF1DOpenQ h L := by
  by_contra hn
  exact (Nine.mk ⟨hk,hn⟩ hg).one_sided he hf

theorem qutrit_rank_three_nine_no_predecessor_cutoff_sixteen (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 6)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 9)
    (hp : NoPred h) (hf : IsFF1DOpenQ h 16) : ∀ L, IsFF1DOpenQ h L :=
  qutrit_rank_three_nine_one_sided_cutoff_sixteen h hk hg (.inl hp) hf

theorem qutrit_rank_three_nine_no_successor_cutoff_sixteen (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 6)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 9)
    (hs : NoSucc h) (hf : IsFF1DOpenQ h 16) : ∀ L, IsFF1DOpenQ h L :=
  qutrit_rank_three_nine_one_sided_cutoff_sixteen h hk hg (.inr hs) hf

theorem qutrit_rank_three_test_twelve (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 6)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 9)
    (hs : NoSucc h) {m : ℕ} (hm : 2 ≤ m) (hd : dim h m = 0) (hle : m+3 ≤ 12)
    (ht : Module.finrank ℂ (GroundSpace1DOpenQ h m) < 2 * (12-m) ∨
      Module.finrank ℂ (GroundSpace1DOpenQ h (m+1)) ≤ 2 * (12-m) - 2)
    (hf : IsFF1DOpenQ h 12) : ∀ L, IsFF1DOpenQ h L := by
  by_contra hn
  exact (Nine.mk ⟨hk,hn⟩ hg).test_twelve hs hm hd hle ht hf

theorem qutrit_rank_three_test_fourteen (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 6)
    (hs : NoSucc h) {m : ℕ} (hm : 2 ≤ m) (hd : dim h m = 0) (hle : m+3 ≤ 14)
    (ht : Module.finrank ℂ (GroundSpace1DOpenQ h m) < 2 * (14-m) ∨
      Module.finrank ℂ (GroundSpace1DOpenQ h (m+1)) ≤ 2 * (14-m) - 2)
    (hf : IsFF1DOpenQ h 14) : ∀ L, IsFF1DOpenQ h L := by
  by_contra hn
  exact (FinCase.mk hk hn).test_fourteen hs hm hd hle ht hf

theorem qutrit_rank_three_g3_nine_quadAlg_tests (h : TwoQuditOp 3)
    (hr : Module.finrank ℂ (rowSpaceQ h) = 3)
    (hg : Module.finrank ℂ (QuadAlg (rowSpaceQ h) 3) = 9)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    (NoPred h → NoSucc h → ∀ n, 13 ≤ n → Module.finrank ℂ (QuadAlg (rowSpaceQ h) n) = 0) ∧
    (NoPred h ∨ NoSucc h → ∀ n, 16 ≤ n → Module.finrank ℂ (QuadAlg (rowSpaceQ h) n) = 0) := by
  let F : Nine h := ⟨⟨(qutrit_rank_three_iff_dimK_six h).mp hr,hn⟩,(hilb_alg h 3).trans hg⟩
  constructor
  · intro hp hs n hle
    rw [← hilb_alg]
    exact hilb_mono_zero (hilb_zero.mpr (F.thirteen hp hs)) hle
  · intro he n hle
    rw [← hilb_alg]
    exact hilb_mono_zero (hilb_zero.mpr (F.one_sided he)) hle

/-- Exhaustive necessary conditions for any finite rank-three example
which still survives at fourteen. -/
theorem qutrit_rank_three_fourteen_reduction (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 6)
    (hf : IsFF1DOpenQ h 14) (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    (Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 9 ∧
      ((¬ NoPred h ∧ ¬ NoSucc h) ∨ LongNine h ∨ LongNine (revOp h))) ∨
    (Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 10 ∧
      ∃ z, LongTen h z ∧ LongTen (revOp h) z) := by
  let F : FinCase h := ⟨hk,hn⟩
  rcases F.window with he | he
  · exact Or.inl ⟨he,(Nine.mk F he).long_cases hf⟩
  obtain ⟨z,S⟩ := F.ten_square he
  exact Or.inr ⟨he,z,S.long hf,S.reverse.long ((isFF1DOpenQ_revOp_iff _ _).mpr hf)⟩

end PU2
