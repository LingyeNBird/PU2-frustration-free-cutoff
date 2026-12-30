module

public import PU2.QutritRank3Move

@[expose] public section


/-!
# Theorem M, dimensions and the first cutoff

In the finite nine stratum with no predecessor plane the generic
restricted dimensions, starting in degree three, are bounded by
3,2,1,0. The resulting upper bounds on ordinary dimensions are
9,11,12,12. From degree six the ordinary dimensions decrease strictly
down to zero, giving the unconditional length-eighteen test.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

/-- The Hilbert function in ground-space notation. -/
def hilb (h : TwoQuditOp 3) (n : ℕ) := Module.finrank ℂ (GroundSpace1DOpenQ h n)

lemma hilb_eq (h : TwoQuditOp 3) (n : ℕ) : hilb h n = Module.finrank ℂ (GS h n) := rfl

lemma hilb_alg (h : TwoQuditOp 3) (n : ℕ) :
    hilb h n = Module.finrank ℂ (QuadAlg (rowSpaceQ h) n) :=
  finrank_groundSpace1DOpenQ_eq_finrank_quadAlg h n

lemma hilb_reverse (h : TwoQuditOp 3) (n : ℕ) : hilb (revOp h) n = hilb h n :=
  finrank_gs_revOp_b4 h n

lemma hilb_positive : 0 < hilb h n ↔ IsFF1DOpenQ h n :=
  (isFF1DOpenQ_iff_finrank_pos _ _).symm

lemma hilb_zero : hilb h n = 0 ↔ ¬ IsFF1DOpenQ h n := by
  rw [← hilb_positive,Nat.not_lt,nonpos_iff_eq_zero]

lemma hilb_mono_zero (he : hilb h m = 0) (hle : m ≤ n) : hilb h n = 0 :=
  hilb_zero.mpr (fun hf => hilb_zero.mp he (isFF1DOpenQ_mono hle hf))

lemma hilb_growth (h : TwoQuditOp 3) (n : ℕ) :
    hilb h (n+1) ≤ hilb h n + dim h (n+1) := growth_bound_generic h n

lemma hilb_tail (F : FinCase h) (hm : 2 ≤ m) (hd : dim h m = 0)
    (hn : m ≤ n) (hf : IsFF1DOpenQ h n) : hilb h n + n ≤ hilb h m + m :=
  tail_cost h hm hn hd F.finite hf

lemma hilb_tail_sub (F : FinCase h) (hm : 2 ≤ m) (hd : dim h m = 0) (hn : m ≤ n) :
    hilb h n ≤ hilb h m - (n-m) := by
  by_cases he : IsFF1DOpenQ h n
  · have := hilb_tail F hm hd hn he
    omega
  rw [hilb_zero.mpr he]
  exact Nat.zero_le _

/-- Last nonzero degree of a chain. -/
structure Last (h : TwoQuditOp 3) (n : ℕ) : Prop where
  alive : IsFF1DOpenQ h n
  dies : ¬ IsFF1DOpenQ h (n+1)

lemma Last.before (H : Last h n) (hm : m ≤ n) : IsFF1DOpenQ h m :=
  isFF1DOpenQ_mono hm H.alive

lemma Last.after (H : Last h n) (hm : n < m) : hilb h m = 0 :=
  hilb_mono_zero (hilb_zero.mpr H.dies) hm

lemma Last.reverse (H : Last h n) : Last (revOp h) n :=
  ⟨(isFF1DOpenQ_revOp_iff _ _).mpr H.alive,fun he => H.dies ((isFF1DOpenQ_revOp_iff _ _).mp he)⟩

lemma Last.finite (H : Last h n) : ¬ ∀ L, IsFF1DOpenQ h L := fun he => H.dies (he _)

lemma Last.unique (H : Last h n) (K : Last h m) : n = m := by
  rcases lt_trichotomy n m with hl | hl | hl
  · exact (H.dies (K.before hl)).elim
  · exact hl
  · exact (K.dies (H.before hl)).elim

theorem FinCase.last (F : FinCase h) : ∃ n, Last h n := by
  classical
  have hd := not_forall.mp F.finite
  have he := Nat.find_spec hd
  have hne : Nat.find hd ≠ 0 := by
    intro hh
    rw [hh,isFF1DOpenQ_iff_finrank_pos,finrank_groundSpace1DOpenQ_zero] at he
    exact he Nat.zero_lt_one
  refine ⟨Nat.find hd - 1,?_,?_⟩
  · by_contra hf
    have := Nat.find_min' hd hf
    omega
  · rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)]

theorem FinCase.last_ge (F : FinCase h) (hf : IsFF1DOpenQ h m) : ∃ n, m ≤ n ∧ Last h n := by
  obtain ⟨n,H⟩ := F.last
  exact ⟨n,le_of_not_gt (fun he => H.dies (isFF1DOpenQ_mono he hf)),H⟩

structure Nine (h : TwoQuditOp 3) : Prop extends FinCase h where
  cubic : hilb h 3 = 9

lemma Nine.reverse (F : Nine h) : Nine (revOp h) := ⟨F.toFinCase.reverse,
  (hilb_reverse _ _).trans F.cubic⟩

lemma Nine.cubic_dim (F : Nine h) : dim h 3 = 3 := by
  rw [F.toFinCase.cubic_dim,← hilb_eq,F.cubic]

lemma Nine.not_square (F : Nine h) (hu : u ≠ 0) : tensorVecQ u u ∉ rowSpaceQ h :=
  F.toFinCase.no_square F.cubic hu

lemma Nine.move (F : Nine h) (hp : NoPred h) : CanMove h :=
  F.toFinCase.nine_move hp F.cubic

/-- The upper bounds of Theorem M in a fixed orientation. -/
structure MBounds (h : TwoQuditOp 3) : Prop where
  d4 : dim h 4 ≤ 2
  d5 : dim h 5 ≤ 1
  d6 : dim h 6 = 0
  g4 : hilb h 4 ≤ 11
  g5 : hilb h 5 ≤ 12
  g6 : hilb h 6 ≤ 12

theorem Nine.bounds_of_move (F : Nine h) (H : CanMove h) : MBounds h := by
  have h₃ := F.cubic_dim
  have d4 : dim h 4 ≤ 2 := (H.descend F.finite (by decide : 3 ≤ 3)).trans (by rw [h₃])
  have d5 : dim h 5 ≤ 1 := (H.descend F.finite (by decide : 3 ≤ 4)).trans (by omega)
  have d6 : dim h 6 = 0 := H.zero F.finite (by decide : 3 ≤ 3) (by omega)
  have g4 : hilb h 4 ≤ 11 := (hilb_growth h 3).trans (by rw [F.cubic]; exact Nat.add_le_add_left d4 9)
  have g5 : hilb h 5 ≤ 12 := (hilb_growth h 4).trans (Nat.add_le_add g4 d5)
  have g6 : hilb h 6 ≤ 12 := (hilb_growth h 5).trans (Nat.add_le_add g5 d6.le)
  exact ⟨d4,d5,d6,g4,g5,g6⟩

theorem Nine.bounds (F : Nine h) (hp : NoPred h) : MBounds h := F.bounds_of_move (F.move hp)

lemma MBounds.later (M : MBounds h) (hn : 6 ≤ n) : dim h n = 0 :=
  dim_zero_of_le h (by decide) hn M.d6

lemma MBounds.tail (M : MBounds h) (F : FinCase h) (hn : 6 ≤ n) :
    hilb h n ≤ 18 - n := by
  have he := hilb_tail_sub F (by decide) M.d6 hn
  have hu := M.g6
  omega

lemma MBounds.last_lt (M : MBounds h) (F : FinCase h) (H : Last h n) : n < 18 := by
  by_contra! hn
  have he := M.tail F (by omega : 6 ≤ n)
  have hh := hilb_positive.mpr H.alive
  omega

lemma MBounds.no_eighteen (M : MBounds h) (F : FinCase h) : ¬ IsFF1DOpenQ h 18 :=
  fun hf => F.finite (cutoff h (by decide) M.d6 (Nat.add_le_add_left M.g6 6) hf)

theorem Nine.no_eighteen (F : Nine h) (hp : NoPred h) : ¬ IsFF1DOpenQ h 18 :=
  (F.bounds hp).no_eighteen F.toFinCase

lemma Nine.five_early (F : Nine h) (hp : NoPred h) (hd : dim h 4 ≤ 1) :
    dim h 5 = 0 ∧ hilb h 5 ≤ 10 := by
  have he : dim h 5 = 0 := (F.move hp).zero F.finite (by decide : 3 ≤ 4) (by omega)
  have h₄ : hilb h 4 ≤ 10 := (hilb_growth h 3).trans (Nat.add_le_add F.cubic.le hd)
  exact ⟨he,(hilb_growth h 4).trans (Nat.add_le_add h₄ he.le)⟩

lemma MBounds.early (M : MBounds h) (hd : dim h 5 = 0) : hilb h 5 ≤ 11 :=
  (hilb_growth h 4).trans (Nat.add_le_add M.g4 hd.le)

lemma MBounds.saturated (M : MBounds h) (F : Nine h) (he : 12 ≤ hilb h 6) :
    hilb h 4 = 11 ∧ hilb h 5 = 12 ∧ hilb h 6 = 12 ∧ dim h 4 = 2 ∧ dim h 5 = 1 := by
  have ⟨d4,d5,d6,g4,g5,g6⟩ := M
  have h₃ := F.cubic
  have h₄ := hilb_growth h 3
  have h₅ := hilb_growth h 4
  have h₆ := hilb_growth h 5
  simp only [Nat.reduceAdd] at h₄ h₅ h₆
  omega

end
end QR3

open QBoundary QBranch

theorem qutrit_rank_three_theorem_M (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 6)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 9)
    (hp : NoPred h) (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    dim h 4 ≤ 2 ∧ dim h 5 ≤ 1 ∧ dim h 6 = 0 ∧
      Module.finrank ℂ (GroundSpace1DOpenQ h 4) ≤ 11 ∧
      Module.finrank ℂ (GroundSpace1DOpenQ h 5) ≤ 12 ∧
      Module.finrank ℂ (GroundSpace1DOpenQ h 6) ≤ 12 ∧ ¬ IsFF1DOpenQ h 18 := by
  let F : QR3.Nine h := ⟨⟨hk,hn⟩,hg⟩
  have M := F.bounds hp
  exact ⟨M.d4,M.d5,M.d6,M.g4,M.g5,M.g6,F.no_eighteen hp⟩

theorem qutrit_rank_three_nine_no_predecessor_cutoff_eighteen (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 6)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 9)
    (hp : NoPred h) (hf : IsFF1DOpenQ h 18) : ∀ L, IsFF1DOpenQ h L := by
  by_contra hn
  exact (QR3.Nine.mk ⟨hk,hn⟩ hg).no_eighteen hp hf

theorem qutrit_rank_three_nine_no_successor_cutoff_eighteen (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 6)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 9)
    (hp : NoSucc h) (hf : IsFF1DOpenQ h 18) : ∀ L, IsFF1DOpenQ h L := by
  have hall := qutrit_rank_three_nine_no_predecessor_cutoff_eighteen (revOp h)
    ((finrank_opKerQ_revOp_b4 h).trans hk) ((finrank_gs_revOp_b4 h 3).trans hg)
    ((noPred_rev h).mpr hp) ((isFF1DOpenQ_revOp_iff _ _).mpr hf)
  exact fun L => (isFF1DOpenQ_revOp_iff _ _).mp (hall L)

end PU2
