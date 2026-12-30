module

public import PU2.QutritRank3G9PosHeight
public import PU2.QutritRank3G9EndDimension

@[expose] public section


/-!
# The fourteen-site test at rank three and cubic dimension nine

For a finite chain, survival at twelve forces all branching sources
to be initial and all branching targets to be terminal. The zero-height
argument excludes survival at fourteen in precisely this situation.

The statements use the kernel of the original complex interaction.
They apply without Hermiticity or positive semidefiniteness. The
homogeneous quadratic algebra uses the bilinear row-space convention.
-/

namespace PU2
namespace QR3.G9
open QBranch

variable {h : TwoQuditOp 3} {n : ℕ}

/-- Both orientations of the positive-height theorem, in the form
needed to enter the zero-height theorem. -/
theorem initial_both (F : Nine h) (hf : IsFF1DOpenQ h 12) :
    Initial h ∧ Initial (revOp h) :=
  ⟨initial_of_twelve F hf,
    initial_of_twelve F.reverse ((isFF1DOpenQ_revOp_iff _ _).mpr hf)⟩

/-- The finite nine stratum dies by degree fourteen. -/
theorem fourteen (F : Nine h) : ¬ IsFF1DOpenQ h 14 := by
  intro hf
  obtain ⟨H,K⟩ := initial_both F (isFF1DOpenQ_mono (by decide) hf)
  exact zero_height F H K hf

theorem tail_zero (F : Nine h) (hn : 14 ≤ n) : hilb h n = 0 :=
  hilb_mono_zero (hilb_zero.mpr (fourteen F)) hn

theorem last_le (F : Nine h) (L : Last h n) : n ≤ 13 :=
  Nat.le_of_not_gt fun hn => fourteen F (L.before hn)

/-- A finite rank-three chain still alive at fourteen must lie in the
square stratum, with the restrictions in both orientations. -/
theorem remaining (F : FinCase h) (hf : IsFF1DOpenQ h 14) :
    hilb h 3 = 10 ∧ ∃ z, LongTen h z ∧ LongTen (revOp h) z := by
  rcases F.window with hg | hg
  · exact (fourteen ⟨F,hg⟩ hf).elim
  obtain ⟨z,A⟩ := F.ten_square hg
  exact ⟨hg,z,A.long hf,A.reverse.long ((isFF1DOpenQ_revOp_iff _ _).mpr hf)⟩

end QR3.G9

open QR3

/-- The open-chain test on the whole cubic-nine stratum. -/
theorem qutrit_rank_three_g3_nine_cutoff_fourteen (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 6)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 9)
    (hf : IsFF1DOpenQ h 14) : ∀ L, IsFF1DOpenQ h L := by
  by_contra hn
  exact G9.fourteen ⟨⟨hk,hn⟩,hg⟩ hf

theorem qutrit_rank_three_g3_nine_iff_fourteen (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 6)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 9) :
    IsFF1DOpenQ h 14 ↔ ∀ L, IsFF1DOpenQ h L :=
  ⟨qutrit_rank_three_g3_nine_cutoff_fourteen h hk hg,fun hall => hall _⟩

/-- A branch with a predecessor, or a reverse branch with a successor,
allows the shorter test. -/
theorem qutrit_rank_three_g3_nine_positive_height_cutoff_twelve (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 6)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 9)
    (hp : ¬ G9.Initial h ∨ ¬ G9.Initial (revOp h))
    (hf : IsFF1DOpenQ h 12) : ∀ L, IsFF1DOpenQ h L := by
  by_contra hn
  exact G9.positive_height_either ⟨⟨hk,hn⟩,hg⟩ hp hf

/-- A version in which the cubic dimension is replaced by the absence
of a nonzero square among the three quadratic relations. -/
theorem qutrit_rank_three_no_square_cutoff_fourteen (h : TwoQuditOp 3)
    (hr : Module.finrank ℂ (rowSpaceQ h) = 3)
    (hs : ∀ z : Qudit 3, z ≠ 0 → tensorVecQ z z ∉ rowSpaceQ h)
    (hf : IsFF1DOpenQ h 14) : ∀ L, IsFF1DOpenQ h L := by
  by_contra hn
  let F : FinCase h := ⟨(qutrit_rank_three_iff_dimK_six h).mp hr,hn⟩
  exact G9.fourteen ⟨F,F.nine_iff.mpr hs⟩ hf

/-- Nilpotency in the row-space quadratic algebra, in the same form as
the earlier one-sided tests. -/
theorem qutrit_rank_three_g3_nine_quadAlg_cutoff_fourteen (h : TwoQuditOp 3)
    (hr : Module.finrank ℂ (rowSpaceQ h) = 3)
    (hg : Module.finrank ℂ (QuadAlg (rowSpaceQ h) 3) = 9)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    ∀ n, 14 ≤ n → Module.finrank ℂ (QuadAlg (rowSpaceQ h) n) = 0 := by
  let F : Nine h := ⟨⟨(qutrit_rank_three_iff_dimK_six h).mp hr,hn⟩,(hilb_alg h 3).trans hg⟩
  intro n hle
  rw [← hilb_alg]
  exact G9.tail_zero F hle

/-- The same test expressed entirely in terms of homogeneous dimensions. -/
theorem qutrit_rank_three_g3_nine_quadAlg_iff_fourteen (h : TwoQuditOp 3)
    (hr : Module.finrank ℂ (rowSpaceQ h) = 3)
    (hg : Module.finrank ℂ (QuadAlg (rowSpaceQ h) 3) = 9) :
    0 < Module.finrank ℂ (QuadAlg (rowSpaceQ h) 14) ↔
      ∀ n, 0 < Module.finrank ℂ (QuadAlg (rowSpaceQ h) n) := by
  simp only [← isFF1DOpenQ_iff_finrank_quadAlg_pos]
  exact qutrit_rank_three_g3_nine_iff_fourteen h
    ((qutrit_rank_three_iff_dimK_six h).mp hr) ((hilb_alg h 3).trans hg)

theorem qutrit_rank_three_g3_nine_quadAlg_nilpotent (h : TwoQuditOp 3)
    (hr : Module.finrank ℂ (rowSpaceQ h) = 3)
    (hg : Module.finrank ℂ (QuadAlg (rowSpaceQ h) 3) = 9) :
    (∃ m, Module.finrank ℂ (QuadAlg (rowSpaceQ h) m) = 0) ↔
      ∀ n, 14 ≤ n → Module.finrank ℂ (QuadAlg (rowSpaceQ h) n) = 0 := by
  constructor
  · rintro ⟨m,hm⟩
    apply qutrit_rank_three_g3_nine_quadAlg_cutoff_fourteen h hr hg
    intro hall
    have hh := (isFF1DOpenQ_iff_finrank_quadAlg_pos h m).mp (hall m)
    omega
  exact fun ht => ⟨14,ht 14 le_rfl⟩

end PU2
