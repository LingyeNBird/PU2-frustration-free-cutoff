module

public import PU2.LowRankProduct
public import PU2.QutritBounds
public import PU2.QutritRank4Exact8
public import PU2.QutritRank3HighG3
public import PU2.QutritRank3G9Main
public import PU2.QutritRank3G10Transition
public import PU2.QutritRank3G10NoPlaneMain
public import PU2.QutritRank3G10BranchedMain

@[expose] public section


/-!
# Exact 1D Open-Chain Frustration-Free Cutoff `L_c(3) = 14` for All Qutrit Interactions

This module closes the rank-3 cubic-ten stratum by combining the branched closure
(`QutritRank3G10BranchedMain`), the unbranched secant bound (`QutritRank3G10NoPlaneMain`),
and the unbranched transition obstruction (`QutritRank3G10Transition`). Together with the
cubic-nine closure (`QutritRank3G9Main`), the finite dichotomy (`QutritRank3HighG3`),
the low-rank product theorem (`LowRankProduct`), the rank-≥4 exact cutoff
(`QutritRank4Exact8`), and the 14-site PSD sharpness witness (`QutritBounds`), this
establishes the unconditional exact cutoff `L_c(3) = 14` across all two-qutrit
interactions `h : TwoQuditOp 3` (with or without Hermiticity / positive semidefiniteness)
as well as the exact degree-14 nilpotency cutoff for all 3-variable quadratic algebras
`QuadAlg (rowSpaceQ h)`.
-/

namespace PU2
open scoped ComplexOrder

/-! ## Cubic-ten stratum at rank three -/

/-- The fourteen-site test on the entire rank-three cubic-ten stratum. -/
theorem qutrit_rank_three_g3_ten_cutoff_fourteen (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 6)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 10)
    (hf : IsFF1DOpenQ h 14) : ∀ L : ℕ, IsFF1DOpenQ h L := by
  by_contra hn
  obtain ⟨hp, hs, hl, hr⟩ := QR3.G10.abc_remaining ⟨hk, hn⟩ hg hf
  have hle := qutrit_rank_three_g3_ten_no_plane_secant_bound h hk hg hp hs hn
  omega

theorem qutrit_rank_three_g3_ten_iff_fourteen (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 6)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 10) :
    IsFF1DOpenQ h 14 ↔ ∀ L : ℕ, IsFF1DOpenQ h L :=
  ⟨qutrit_rank_three_g3_ten_cutoff_fourteen h hk hg, fun hall => hall 14⟩

/-! ## Exact rank-three 1D open-chain cutoff `L_c(3, 3) = 14` -/

/-- Every rank-three two-qutrit operator (`dim ker h = 6`) that is frustration-free
on an open chain of length 14 is frustration-free on all open chains. -/
theorem qutrit_rank_three_1d_open_cutoff_upper (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 6)
    (hf : IsFF1DOpenQ h 14) : ∀ L : ℕ, IsFF1DOpenQ h L := by
  by_contra hn
  have hr : Module.finrank ℂ (rowSpaceQ h) = 3 := (qutrit_rank_three_iff_dimK_six h).mpr hk
  obtain ⟨_, _, h9 | h10⟩ := qutrit_rank_three_finite_dichotomy h hr hn
  · exact hn (qutrit_rank_three_g3_nine_cutoff_fourteen h hk h9.1 hf)
  · exact hn (qutrit_rank_three_g3_ten_cutoff_fourteen h hk h10.1 hf)

theorem qutrit_rank_three_rowSpace_1d_open_cutoff_upper (h : TwoQuditOp 3)
    (hr : Module.finrank ℂ (rowSpaceQ h) = 3)
    (hf : IsFF1DOpenQ h 14) : ∀ L : ℕ, IsFF1DOpenQ h L :=
  qutrit_rank_three_1d_open_cutoff_upper h ((qutrit_rank_three_iff_dimK_six h).mp hr) hf

theorem qutrit_rank_three_1d_open_cutoff_iff (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 6) :
    IsFF1DOpenQ h 14 ↔ ∀ L : ℕ, IsFF1DOpenQ h L :=
  ⟨qutrit_rank_three_1d_open_cutoff_upper h hk, fun hall => hall 14⟩

theorem qutrit_rank_three_rowSpace_1d_open_cutoff_iff (h : TwoQuditOp 3)
    (hr : Module.finrank ℂ (rowSpaceQ h) = 3) :
    IsFF1DOpenQ h 14 ↔ ∀ L : ℕ, IsFF1DOpenQ h L :=
  ⟨qutrit_rank_three_rowSpace_1d_open_cutoff_upper h hr, fun hall => hall 14⟩

/-- Any qutrit interaction surviving length 13 and dying at length 14 necessarily has
row-space rank 3 (kernel dimension 6). -/
lemma qutrit_rank_three_of_survives_13_dies_14 {h : TwoQuditOp 3}
    (h13 : IsFF1DOpenQ h 13) (h14 : ¬ IsFF1DOpenQ h 14) :
    Module.finrank ℂ (rowSpaceQ h) = 3 ∧ Module.finrank ℂ (opKerQ h) = 6 := by
  have hlt : ¬ Module.finrank ℂ (rowSpaceQ h) < 3 := fun hr =>
    h14 ((low_rowRank_ff_all_geometries h hr).1 14)
  have hge : ¬ 4 ≤ Module.finrank ℂ (rowSpaceQ h) := fun hr =>
    h14 (qutrit_rank_ge_four_1d_open_cutoff_upper h hr (isFF1DOpenQ_mono (by decide) h13) 14)
  have hr : Module.finrank ℂ (rowSpaceQ h) = 3 := by omega
  exact ⟨hr, (qutrit_rank_three_iff_dimK_six h).mp hr⟩

/-- PSD sharpness witness for the rank-three cutoff `L_c(3, 3) = 14`. -/
theorem qutrit_rank_three_1d_open_lower_14 :
    ∃ h : TwoQuditOp 3, h.PosSemidef ∧
      Module.finrank ℂ (opKerQ h) = 6 ∧ Module.finrank ℂ (rowSpaceQ h) = 3 ∧
      IsFF1DOpenQ h 13 ∧ ¬ IsFF1DOpenQ h 14 := by
  obtain ⟨h, hpsd, h13, h14⟩ := qutrit_1d_open_lower_14
  obtain ⟨hr, hk⟩ := qutrit_rank_three_of_survives_13_dies_14 h13 h14
  exact ⟨h, hpsd, hk, hr, h13, h14⟩

theorem qutrit_rank_three_1d_open_cutoff_exact :
    (∀ h : TwoQuditOp 3, Module.finrank ℂ (opKerQ h) = 6 →
      IsFF1DOpenQ h 14 → ∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (opKerQ h) = 6 ∧
      IsFF1DOpenQ h 13 ∧ ¬ IsFF1DOpenQ h 14) := by
  obtain ⟨h, hpsd, hk, _, h13, h14⟩ := qutrit_rank_three_1d_open_lower_14
  exact ⟨qutrit_rank_three_1d_open_cutoff_upper, ⟨h, hpsd, hk, h13, h14⟩⟩

theorem qutrit_rank_three_1d_open_least :
    IsLeast {n : ℕ | ∀ h : TwoQuditOp 3, Module.finrank ℂ (opKerQ h) = 6 →
      IsFF1DOpenQ h n → ∀ L : ℕ, IsFF1DOpenQ h L} 14 := by
  refine ⟨qutrit_rank_three_1d_open_cutoff_upper, fun n hn => ?_⟩
  by_contra hlt
  obtain ⟨h, _, hk, _, h13, h14⟩ := qutrit_rank_three_1d_open_lower_14
  exact h14 (hn h hk (isFF1DOpenQ_mono (by omega) h13) 14)

theorem qutrit_rank_three_1d_open_least_psd :
    IsLeast {n : ℕ | ∀ h : TwoQuditOp 3, h.PosSemidef →
      Module.finrank ℂ (opKerQ h) = 6 →
      IsFF1DOpenQ h n → ∀ L : ℕ, IsFF1DOpenQ h L} 14 := by
  refine ⟨fun h _ hk hf => qutrit_rank_three_1d_open_cutoff_upper h hk hf, fun n hn => ?_⟩
  by_contra hlt
  obtain ⟨h, hpsd, hk, _, h13, h14⟩ := qutrit_rank_three_1d_open_lower_14
  exact h14 (hn h hpsd hk (isFF1DOpenQ_mono (by omega) h13) 14)

/-! ## Unconditional exact qutrit 1D open-chain cutoff `L_c(3) = 14` across all ranks -/

/-- Unconditional upper bound across all 10 qutrit ranks `r = 0..9`:
every two-qutrit interaction frustration-free on length 14 is frustration-free on all lengths. -/
theorem qutrit_1d_open_cutoff_upper_14 :
    ∀ h : TwoQuditOp 3, IsFF1DOpenQ h 14 → ∀ L : ℕ, IsFF1DOpenQ h L := by
  intro h hf
  rcases lt_trichotomy (Module.finrank ℂ (rowSpaceQ h)) 3 with hlt | heq | hgt
  · exact (low_rowRank_ff_all_geometries h hlt).1
  · exact qutrit_rank_three_rowSpace_1d_open_cutoff_upper h heq hf
  · exact qutrit_rank_ge_four_1d_open_cutoff_upper h hgt (isFF1DOpenQ_mono (by decide) hf)

theorem qutrit_1d_open_cutoff_iff_14 :
    ∀ h : TwoQuditOp 3, IsFF1DOpenQ h 14 ↔ ∀ L : ℕ, IsFF1DOpenQ h L :=
  fun h => ⟨qutrit_1d_open_cutoff_upper_14 h, fun hall => hall 14⟩

theorem qutrit_1d_open_cutoff_exact_14 :
    (∀ h : TwoQuditOp 3, IsFF1DOpenQ h 14 → ∀ L : ℕ, IsFF1DOpenQ h L) ∧
    (∃ h : TwoQuditOp 3, h.PosSemidef ∧ IsFF1DOpenQ h 13 ∧ ¬ IsFF1DOpenQ h 14) :=
  ⟨qutrit_1d_open_cutoff_upper_14, qutrit_1d_open_lower_14⟩

theorem qutrit_1d_open_cutoff_isLeast_14 :
    IsLeast {n : ℕ | ∀ h : TwoQuditOp 3, IsFF1DOpenQ h n → ∀ L : ℕ, IsFF1DOpenQ h L} 14 := by
  refine ⟨qutrit_1d_open_cutoff_upper_14, fun n hn => ?_⟩
  by_contra hlt
  obtain ⟨h, _, h13, h14⟩ := qutrit_1d_open_lower_14
  exact h14 (hn h (isFF1DOpenQ_mono (by omega) h13) 14)

theorem qutrit_1d_open_psd_cutoff_isLeast_14 :
    IsLeast {n : ℕ | ∀ h : TwoQuditOp 3, h.PosSemidef →
      IsFF1DOpenQ h n → ∀ L : ℕ, IsFF1DOpenQ h L} 14 := by
  refine ⟨fun h _ hf => qutrit_1d_open_cutoff_upper_14 h hf, fun n hn => ?_⟩
  by_contra hlt
  obtain ⟨h, hpsd, h13, h14⟩ := qutrit_1d_open_lower_14
  exact h14 (hn h hpsd (isFF1DOpenQ_mono (by omega) h13) 14)

/-! ## Exact degree-14 nilpotency cutoff for qutrit quadratic algebras -/

theorem qutrit_quadAlg_iff_14 (h : TwoQuditOp 3) :
    0 < Module.finrank ℂ (QuadAlg (rowSpaceQ h) 14) ↔
      ∀ n : ℕ, 0 < Module.finrank ℂ (QuadAlg (rowSpaceQ h) n) := by
  simp only [← isFF1DOpenQ_iff_finrank_quadAlg_pos]
  exact qutrit_1d_open_cutoff_iff_14 h

theorem qutrit_quadAlg_nilpotent_14 (h : TwoQuditOp 3) :
    (∃ m : ℕ, Module.finrank ℂ (QuadAlg (rowSpaceQ h) m) = 0) ↔
      ∀ n : ℕ, 14 ≤ n → Module.finrank ℂ (QuadAlg (rowSpaceQ h) n) = 0 := by
  constructor
  · rintro ⟨m, hm⟩ n hn
    by_contra hpos
    have hffn : IsFF1DOpenQ h n :=
      (isFF1DOpenQ_iff_finrank_quadAlg_pos h n).mpr (Nat.pos_of_ne_zero hpos)
    have hffm : IsFF1DOpenQ h m :=
      qutrit_1d_open_cutoff_upper_14 h (isFF1DOpenQ_mono hn hffn) m
    have hpm : 0 < Module.finrank ℂ (QuadAlg (rowSpaceQ h) m) :=
      (isFF1DOpenQ_iff_finrank_quadAlg_pos h m).mp hffm
    omega
  · exact fun hall => ⟨14, hall 14 le_rfl⟩

theorem qutrit_rank_three_quadAlg_iff_14 (h : TwoQuditOp 3)
    (_hr : Module.finrank ℂ (rowSpaceQ h) = 3) :
    0 < Module.finrank ℂ (QuadAlg (rowSpaceQ h) 14) ↔
      ∀ n : ℕ, 0 < Module.finrank ℂ (QuadAlg (rowSpaceQ h) n) :=
  qutrit_quadAlg_iff_14 h

theorem qutrit_rank_three_quadAlg_nilpotent_14 (h : TwoQuditOp 3)
    (_hr : Module.finrank ℂ (rowSpaceQ h) = 3) :
    (∃ m : ℕ, Module.finrank ℂ (QuadAlg (rowSpaceQ h) m) = 0) ↔
      ∀ n : ℕ, 14 ≤ n → Module.finrank ℂ (QuadAlg (rowSpaceQ h) n) = 0 :=
  qutrit_quadAlg_nilpotent_14 h

theorem qutrit_quadAlg_nilpotency_cutoff_exact_14 :
    (∀ h : TwoQuditOp 3,
      0 < Module.finrank ℂ (QuadAlg (rowSpaceQ h) 14) ↔
        ∀ n : ℕ, 0 < Module.finrank ℂ (QuadAlg (rowSpaceQ h) n)) ∧
    (∀ h : TwoQuditOp 3,
      (∃ m : ℕ, Module.finrank ℂ (QuadAlg (rowSpaceQ h) m) = 0) ↔
        ∀ n : ℕ, 14 ≤ n → Module.finrank ℂ (QuadAlg (rowSpaceQ h) n) = 0) ∧
    (∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (rowSpaceQ h) = 3 ∧
      0 < Module.finrank ℂ (QuadAlg (rowSpaceQ h) 13) ∧
      Module.finrank ℂ (QuadAlg (rowSpaceQ h) 14) = 0) := by
  refine ⟨qutrit_quadAlg_iff_14, qutrit_quadAlg_nilpotent_14, ?_⟩
  obtain ⟨h, hpsd, _, hr, h13, h14⟩ := qutrit_rank_three_1d_open_lower_14
  have hp13 : 0 < Module.finrank ℂ (QuadAlg (rowSpaceQ h) 13) :=
    (isFF1DOpenQ_iff_finrank_quadAlg_pos h 13).mp h13
  have hz14 : Module.finrank ℂ (QuadAlg (rowSpaceQ h) 14) = 0 := by
    by_contra hne
    exact h14 ((isFF1DOpenQ_iff_finrank_quadAlg_pos h 14).mpr (Nat.pos_of_ne_zero hne))
  exact ⟨h, hpsd, hr, hp13, hz14⟩

end PU2
