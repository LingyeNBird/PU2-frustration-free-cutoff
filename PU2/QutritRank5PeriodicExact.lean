module

public import PU2.QutritRank5PeriodicSharp
public import PU2.QutritRank5PeriodicRegular
public import PU2.QutritRank5PeriodicPlaneEnd
public import PU2.QutritRank5PeriodicSeam
public import PU2.QutritRank5Exact

@[expose] public section


/-!
# Exact rank-five periodic test for open qutrit chains

The sharp lower example satisfies all the periodic tests of lengths 2, 3, 4.
At length 5 a cyclic ground state forces survival on every open chain.
The input interaction for the implication can be any complex operator.
-/

namespace PU2

namespace PeriodicFive

variable {h : Op}

lemma exclude_linear (r : Regular h) (s : Regular (revOp h))
    (d : DoubleLine h) (e : DoubleLine (revOp h)) : ¬ HasLinear h := by
  intro hl
  rcases classify_linear hl with hp|hp|ht
  · exact not_plane r d hp
  · exact not_plane s e hp
  · exact not_twist r d ht

/-- The previously outstanding nonsingular part of the four-dimensional case. -/
theorem branch_four (hk : Module.finrank ℂ (opKerQ h) = 4)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 4)
    (hp : IsFF1DPeriodicQ h 5) (hs : ¬ BothSing3 h) :
    IsFF1DOpenQ h 6 := by
  by_contra hn
  obtain ⟨C⟩ := has_cycle hp
  have r := C.regular hk hg hn hs
  have s := C.reg_rev r
  obtain ⟨_,hd⟩ := C.obstruction r
  obtain ⟨_,he⟩ := C.opposite.obstruction s
  exact hd.linear.elim (exclude_linear r s hd.doubleLine he.doubleLine)
    (exclude_linear s r he.doubleLine hd.doubleLine)

end PeriodicFive

theorem qutrit_rank_five_1d_periodic_cutoff_upper (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 4) (hp : IsFF1DPeriodicQ h 5) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  have h5 : IsFF1DOpenQ h 5 := (PeriodicFive.has_cycle hp).some.open5
  by_cases h2 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 2
  · exact per5_dim_le_two_branch_ff h hp (.inl h2)
  by_cases h3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 3
  · exact qutrit_dimK_four_g3_three_complete_ff h hk h3 (.inr hp)
  by_cases h4 : 5 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3)
  · exact qutrit_dimK_four_g3_ge_five_ff h hk h4 h5
  by_cases hs : BothSing3 h
  · exact qutrit_dimK_four_g3_ge_four_both_sing_ff h hk (by omega) h5 hs
  exact qutrit_dimK_four_1d_open_cutoff_upper h hk
    (PeriodicFive.branch_four hk (by omega) hp hs)

/-- Equivalent rank convention via the dimension of the row space. -/
theorem qutrit_rank_five_1d_periodic_of_rank (h : TwoQuditOp 3)
    (hr : Module.finrank ℂ (rowSpaceQ h) = 5) (hp : IsFF1DPeriodicQ h 5) :
    ∀ L : ℕ, IsFF1DOpenQ h L := by
  have hd := finrank_opKerQ_add_rowSpaceQ h
  rw [hr] at hd
  norm_num at hd
  exact qutrit_rank_five_1d_periodic_cutoff_upper h (by omega) hp

end PU2
