module

public import PU2.QutritRank3G10BothKernelsFixed
public import PU2.QutritRank3G10OffBinaryPaths
public import PU2.QutritRank3G10Transition

@[expose] public section


/-!
# Fourteen sites for the branched cubic-ten stratum

The entry point is branched_cutoff_fourteen. Its branch hypothesis
is the negation of simultaneous predecessor and successor uniqueness.
The direction and plane formulations below convert explicit local
witnesses to that hypothesis. No positivity or self-adjointness
assumption on the two-site operator is needed.

Theorem C is imported from QutritRank3G10Transition. The last section
combines it with the branch theorem to record exactly the hypotheses
that remain after these cases.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module

/-! ## Recognizing a plane of neighbors -/

def BranchWitness (h : TwoQuditOp 3) :=
  ∃ x : V, x ≠ 0 ∧ (2 ≤ finrank ℂ (pred h x) ∨ 2 ≤ finrank ℂ (succ h x))

lemma pred_witness : ¬ NoPred h ↔ ∃ x : V, x ≠ 0 ∧ 2 ≤ finrank ℂ (pred h x) := by
  constructor
  · intro hp
    unfold NoPred at hp
    push Not at hp
    exact hp
  rintro ⟨x,hx,hp⟩ h₀
  exact (by decide : ¬ 2 ≤ 1) (hp.trans (h₀ x hx))

lemma succ_witness : ¬ NoSucc h ↔ ∃ x : V, x ≠ 0 ∧ Branches h x := by
  constructor
  · intro hs
    unfold NoSucc at hs
    push Not at hs
    exact hs
  rintro ⟨x,hx,hs⟩ h₀
  exact (by decide : ¬ 2 ≤ 1) (hs.trans (h₀ x hx))

lemma branch_iff : ¬ (NoPred h ∧ NoSucc h) ↔ BranchWitness h := by
  constructor
  · intro hn
    by_cases hp : NoPred h
    · obtain ⟨x,hx,hb⟩ := succ_witness.mp (fun hs => hn ⟨hp,hs⟩)
      exact ⟨x,hx,Or.inr hb⟩
    obtain ⟨x,hx,hb⟩ := pred_witness.mp hp
    exact ⟨x,hx,Or.inl hb⟩
  rintro ⟨x,hx,hb⟩ ⟨hp,hs⟩
  exact (by decide : ¬ 2 ≤ 1) (hb.elim (fun ht => ht.trans (hp x hx))
    (fun ht => ht.trans (hs x hx)))

lemma branch_reverse : BranchWitness (revOp h) ↔ BranchWitness h := by
  rw [← branch_iff,← branch_iff,noPred_rev,noSucc_rev,and_comm]

lemma branch_from_left (hx : x ≠ 0) (hy : y ≠ 0)
    (he : ∀ v, ev y v = 0 → tensorVecQ x v ∈ opKerQ h) : BranchWitness h := by
  have hh : LinearMap.ker (ev y) ≤ succ h x := by
    intro v hv
    exact he v (LinearMap.mem_ker.mp hv)
  exact ⟨x,hx,Or.inr ((plane_dim hy).ge.trans (Submodule.finrank_mono hh))⟩

lemma branch_from_right (hx : x ≠ 0) (hy : y ≠ 0)
    (he : ∀ v, ev y v = 0 → tensorVecQ v x ∈ opKerQ h) : BranchWitness h := by
  have hh : LinearMap.ker (ev y) ≤ pred h x := by
    intro v hv
    exact he v (LinearMap.mem_ker.mp hv)
  exact ⟨x,hx,Or.inl ((plane_dim hy).ge.trans (Submodule.finrank_mono hh))⟩

/-- Any two independent neighbors already certify branching. -/
lemma branch_from_pair (hx : x ≠ 0) (hi : LinearIndependent ℂ ![u,v])
    (he : (tensorVecQ x u ∈ opKerQ h ∧ tensorVecQ x v ∈ opKerQ h) ∨
      (tensorVecQ u x ∈ opKerQ h ∧ tensorVecQ v x ∈ opKerQ h)) : BranchWitness h := by
  refine ⟨x,hx,?_⟩
  rcases he with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · exact Or.inr (at_least_two (S := succ h x) hi hu hv)
  exact Or.inl (at_least_two (S := pred h x) hi hu hv)

/-! ## Finite chains -/

/-- This includes the single branching side in either orientation,
the mixed branch off the binary line, the additional product, and
the two-sided chart with only the square product. -/
theorem branched_square (A : Square h z) (ha : ¬ (NoPred h ∧ NoSucc h)) :
    ¬ IsFF1DOpenQ h 14 :=
  branched_reduction A ha (Twin.solve h)

theorem branched_finite (F : FinCase h) (hg : hilb h 3 = 10)
    (ha : ¬ (NoPred h ∧ NoSucc h)) : ¬ IsFF1DOpenQ h 14 := by
  obtain ⟨z,A⟩ := F.ten_square hg
  exact branched_square A ha

theorem branched_tail_zero (F : FinCase h) (hg : hilb h 3 = 10)
    (ha : ¬ (NoPred h ∧ NoSucc h)) (hn : 14 ≤ n) : hilb h n = 0 :=
  hilb_mono_zero (hilb_zero.mpr (branched_finite F hg ha)) hn

theorem branched_last_le (F : FinCase h) (hg : hilb h 3 = 10)
    (ha : ¬ (NoPred h ∧ NoSucc h)) (H : Last h n) : n ≤ 13 :=
  Nat.le_of_not_gt fun hn => branched_finite F hg ha (H.before hn)

theorem branched_last (F : FinCase h) (hg : hilb h 3 = 10)
    (ha : ¬ (NoPred h ∧ NoSucc h)) : ∃ n, Last h n ∧ n ≤ 13 := by
  obtain ⟨n,H⟩ := F.last
  exact ⟨n,H,branched_last_le F hg ha H⟩

theorem branched_ground_zero (F : FinCase h) (hg : hilb h 3 = 10)
    (ha : ¬ (NoPred h ∧ NoSucc h)) (hn : 14 ≤ n) : GroundSpace1DOpenQ h n = ⊥ :=
  Submodule.finrank_eq_zero.mp (branched_tail_zero F hg ha hn)

/-! ## Operator and relation-space statements -/

/-- The fourteen-site implication for every branched rank-three
operator in the cubic-ten stratum. -/
theorem branched_cutoff_fourteen (h : TwoQuditOp 3)
    (hk : finrank ℂ (opKerQ h) = 6) (hg : finrank ℂ (GroundSpace1DOpenQ h 3) = 10)
    (ha : ¬ (NoPred h ∧ NoSucc h)) (hf : IsFF1DOpenQ h 14) : ∀ L, IsFF1DOpenQ h L := by
  by_contra hn
  exact branched_finite ⟨hk,hn⟩ hg ha hf

theorem branched_cutoff_of_or (h : TwoQuditOp 3)
    (hk : finrank ℂ (opKerQ h) = 6) (hg : finrank ℂ (GroundSpace1DOpenQ h 3) = 10)
    (ha : (¬ NoPred h) ∨ (¬ NoSucc h)) (hf : IsFF1DOpenQ h 14) :
    ∀ L, IsFF1DOpenQ h L :=
  branched_cutoff_fourteen h hk hg (fun hh => ha.elim (· hh.1) (· hh.2)) hf

theorem branched_cutoff_of_plane (h : TwoQuditOp 3)
    (hk : finrank ℂ (opKerQ h) = 6) (hg : finrank ℂ (GroundSpace1DOpenQ h 3) = 10)
    (ha : BranchWitness h) (hf : IsFF1DOpenQ h 14) : ∀ L, IsFF1DOpenQ h L :=
  branched_cutoff_fourteen h hk hg (branch_iff.mpr ha) hf

theorem branched_rank_three (h : TwoQuditOp 3)
    (hr : finrank ℂ (rowSpaceQ h) = 3) (hg : finrank ℂ (GroundSpace1DOpenQ h 3) = 10)
    (ha : ¬ (NoPred h ∧ NoSucc h)) (hf : IsFF1DOpenQ h 14) : ∀ L, IsFF1DOpenQ h L :=
  branched_cutoff_fourteen h ((qutrit_rank_three_iff_dimK_six h).mp hr) hg ha hf

/-- For the original interaction, testing exactly fourteen sites
is equivalent to testing every length. The reverse direction is
just specialization, so the forward implication contains the
entire finite obstruction. -/
theorem branched_iff (h : TwoQuditOp 3)
    (hk : finrank ℂ (opKerQ h) = 6) (hg : finrank ℂ (GroundSpace1DOpenQ h 3) = 10)
    (ha : ¬ (NoPred h ∧ NoSucc h)) :
    IsFF1DOpenQ h 14 ↔ ∀ L, IsFF1DOpenQ h L :=
  ⟨branched_cutoff_fourteen h hk hg ha,fun hff => hff 14⟩

theorem branched_alg_tail (h : TwoQuditOp 3)
    (hr : finrank ℂ (rowSpaceQ h) = 3) (hg : finrank ℂ (QuadAlg (rowSpaceQ h) 3) = 10)
    (ha : ¬ (NoPred h ∧ NoSucc h)) (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    ∀ n, 14 ≤ n → finrank ℂ (QuadAlg (rowSpaceQ h) n) = 0 := by
  intro n hle
  rw [← hilb_alg]
  exact branched_tail_zero ⟨(qutrit_rank_three_iff_dimK_six h).mp hr,hn⟩
    ((hilb_alg _ _).trans hg) ha hle

theorem branched_alg_fourteen (h : TwoQuditOp 3)
    (hr : finrank ℂ (rowSpaceQ h) = 3) (hg : finrank ℂ (QuadAlg (rowSpaceQ h) 3) = 10)
    (ha : ¬ (NoPred h ∧ NoSucc h)) (hf : 0 < finrank ℂ (QuadAlg (rowSpaceQ h) 14)) :
    ∀ n, 0 < finrank ℂ (QuadAlg (rowSpaceQ h) n) := by
  have hh := branched_rank_three h hr ((hilb_alg _ _).trans hg) ha
    (hilb_positive.mp (by rwa [hilb_alg]))
  intro n
  rw [← hilb_alg,hilb_positive]
  exact hh n

/-! ## Theorem C and both orientations of the first boundary

The branch result removes the uniqueness hypotheses when applying
Theorem C to a boundary of rank at most two. One may supply a
single covector instead of computing the minimum over all covectors.
-/

theorem fifth_cutoff_fourteen (h : TwoQuditOp 3) (hk : finrank ℂ (opKerQ h) = 6)
    (hg : finrank ℂ (GroundSpace1DOpenQ h 3) = 10)
    (hd : dim h 5 ≤ 2 ∨ dim (revOp h) 5 ≤ 2)
    (hf : IsFF1DOpenQ h 14) : ∀ L, IsFF1DOpenQ h L := by
  by_cases ha : NoPred h ∧ NoSucc h
  · exact theorem_C h hk hg ha.1 ha.2 hd hf
  exact branched_cutoff_fourteen h hk hg ha hf

theorem fixed_cutoff_fourteen (h : TwoQuditOp 3) (hk : finrank ℂ (opKerQ h) = 6)
    (hg : finrank ℂ (GroundSpace1DOpenQ h 3) = 10) (x : V)
    (hd : finrank ℂ (D h 5 x) ≤ 2 ∨ finrank ℂ (D (revOp h) 5 x) ≤ 2)
    (hf : IsFF1DOpenQ h 14) : ∀ L, IsFF1DOpenQ h L :=
  fifth_cutoff_fourteen h hk hg
    (hd.imp (fun he => (dim_le _ _ _).trans he) (fun he => (dim_le _ _ _).trans he)) hf

lemma fifth_iff (h : TwoQuditOp 3) :
    dim h 5 ≤ 2 ↔ ∃ x, finrank ℂ (D h 5 x) ≤ 2 := by
  constructor
  · intro hd
    obtain ⟨x,hx⟩ := exists_dim_eq h 5
    exact ⟨x,hx.le.trans hd⟩
  rintro ⟨x,hx⟩
  exact (dim_le _ _ _).trans hx

lemma fifth_either_iff (h : TwoQuditOp 3) :
    (dim h 5 ≤ 2 ∨ dim (revOp h) 5 ≤ 2) ↔
    ∃ x, finrank ℂ (D h 5 x) ≤ 2 ∨ finrank ℂ (D (revOp h) 5 x) ≤ 2 := by
  rw [fifth_iff,fifth_iff]
  constructor
  · rintro (⟨x,hx⟩|⟨x,hx⟩)
    · exact ⟨x,Or.inl hx⟩
    exact ⟨x,Or.inr hx⟩
  rintro ⟨x,hx⟩
  exact hx.imp (fun he => ⟨x,he⟩) (fun he => ⟨x,he⟩)

/-- The finite statement accepts either a physical branch or a
boundary test. Its hypotheses do not require choosing a square. -/
theorem abc_finite (F : FinCase h) (hg : hilb h 3 = 10)
    (he : BranchWitness h ∨ dim h 5 ≤ 2 ∨ dim (revOp h) 5 ≤ 2) :
    ¬ IsFF1DOpenQ h 14 := by
  intro hf
  rcases he with hb|hd
  · exact branched_finite F hg (branch_iff.mpr hb) hf
  exact F.finite (fifth_cutoff_fourteen h F.dimK hg hd hf)

theorem abc_tail (F : FinCase h) (hg : hilb h 3 = 10)
    (he : BranchWitness h ∨ dim h 5 ≤ 2 ∨ dim (revOp h) 5 ≤ 2) (hn : 14 ≤ n) :
    hilb h n = 0 :=
  hilb_mono_zero (hilb_zero.mpr (abc_finite F hg he)) hn

/-! ## Consequences for a putative finite survivor

These are necessary conditions only. The hypotheses in the
remaining case include uniqueness on both sides and the exact
minimum at degree five on both sides. -/

theorem abc_unbranched (F : FinCase h) (hg : hilb h 3 = 10)
    (hf : IsFF1DOpenQ h 14) : NoPred h ∧ NoSucc h :=
  of_not_not fun hn => branched_finite F hg hn hf

theorem abc_remaining (F : FinCase h) (hg : hilb h 3 = 10)
    (hf : IsFF1DOpenQ h 14) :
    NoPred h ∧ NoSucc h ∧ dim h 5 = 3 ∧ dim (revOp h) 5 = 3 := by
  obtain ⟨hp,hs⟩ := abc_unbranched F hg hf
  obtain ⟨_,A⟩ := F.ten_square hg
  exact ⟨hp,hs,remaining_five A hp hs hf⟩

theorem abc_fixed_bounds (F : FinCase h) (hg : hilb h 3 = 10)
    (hf : IsFF1DOpenQ h 14) (x : V) :
    3 ≤ finrank ℂ (D h 5 x) ∧ 3 ≤ finrank ℂ (D (revOp h) 5 x) := by
  obtain ⟨_,_,hl,hr⟩ := abc_remaining F hg hf
  exact ⟨hl.ge.trans (dim_le _ _ _),hr.ge.trans (dim_le _ _ _)⟩

theorem abc_fifth_minima (F : FinCase h) (hg : hilb h 3 = 10)
    (hf : IsFF1DOpenQ h 14) :
    (∃ x, finrank ℂ (D h 5 x) = 3) ∧ (∃ y, finrank ℂ (D (revOp h) 5 y) = 3) := by
  obtain ⟨_,_,hl,hr⟩ := abc_remaining F hg hf
  obtain ⟨x,hx⟩ := exists_dim_eq h 5
  obtain ⟨y,hy⟩ := exists_dim_eq (revOp h) 5
  exact ⟨⟨x,hx.trans hl⟩,⟨y,hy.trans hr⟩⟩

theorem abc_survival (h : TwoQuditOp 3) (hk : finrank ℂ (opKerQ h) = 6)
    (hg : finrank ℂ (GroundSpace1DOpenQ h 3) = 10)
    (hf : IsFF1DOpenQ h 14) (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    NoPred h ∧ NoSucc h ∧ dim h 5 = 3 ∧ dim (revOp h) 5 = 3 ∧
      ∃ z, LongTen h z ∧ LongTen (revOp h) z := by
  let F : FinCase h := ⟨hk,hn⟩
  obtain ⟨hp,hs,hl,hr⟩ := abc_remaining F hg hf
  obtain ⟨z,A⟩ := F.ten_square hg
  exact ⟨hp,hs,hl,hr,z,A.long hf,A.reverse.long ((isFF1DOpenQ_revOp_iff _ _).mpr hf)⟩

theorem abc_square (A : Square h z) (hf : IsFF1DOpenQ h 14) :
    NoPred h ∧ NoSucc h ∧ dim h 5 = 3 ∧ dim (revOp h) 5 = 3 :=
  abc_remaining A.base A.g3 hf

theorem abc_only_square (A : Square h z) (hf : IsFF1DOpenQ h 14) : OnlySquare h z :=
  ⟨A,fun he => extra_product A he hf⟩

theorem abc_simple (A : Square h z) (hf : IsFF1DOpenQ h 14) (x : V) :
    SimpleIn h x ∧ SimpleOut h x := by
  obtain ⟨hp,hs,_⟩ := abc_square A hf
  exact ⟨simple_of_no_pred hp x,simple_of_no_succ hs x⟩

theorem abc_fourth (A : Square h z) (hf : IsFF1DOpenQ h 14) :
    finrank ℂ (D h 4 z) = 8 ∧ finrank ℂ (D (revOp h) 4 z) = 8 := by
  obtain ⟨hi,ho⟩ := abc_simple A hf z
  exact ⟨(A.simple_out ho).1,(A.reverse.simple_out (simpleOut_rev.mpr hi)).1⟩

theorem abc_ranges (A : Square h z) (hf : IsFF1DOpenQ h 14) :
    LinearMap.range (cut h 3 z) = D h 3 z ∧
    LinearMap.range (cut (revOp h) 3 z) = D (revOp h) 3 z := by
  obtain ⟨hl,hr⟩ := abc_fourth A hf
  exact ⟨A.z_range hl,A.reverse.z_range hr⟩

theorem abc_no_path (A : Square h z) (hf : IsFF1DOpenQ h 14) :
    NoPath h 14 ∧ NoPath (revOp h) 14 := by
  obtain ⟨hp,hs,_⟩ := abc_square A hf
  exact ⟨A.no_path_fourteen hp,A.reverse.no_path_fourteen ((noPred_rev _).mpr hs)⟩

/-- The earlier plateau budgets are available in either orientation
once the branch alternatives have been removed. -/
theorem abc_budget (A : Square h z) (hf : IsFF1DOpenQ h 14)
    (hm : 2 ≤ m) (hl : m ≤ 7) (hd : dim h m = 0 ∨ dim (revOp h) m = 0) :
    38 < hilb h m + 3*m := by
  obtain ⟨hp,hs,_⟩ := abc_square A hf
  by_contra! he
  rcases hd with hd|hd
  · exact plain_budget A hp hs hm hl hd he hf
  exact plain_budget A.reverse ((noPred_rev _).mpr hs) ((noSucc_rev _).mpr hp)
    hm hl hd (by rwa [hilb_reverse]) ((isFF1DOpenQ_revOp_iff _ _).mpr hf)

/-- The same square can be used in both orientations. These data
are conditional on finiteness and survival of the fourteen-site
test. The count at degree five uses only growth from degree four
and the exact first-boundary minimum from Theorem C. -/
structure ABCProfile (h : TwoQuditOp 3) (z : V) : Prop where
  only : OnlySquare h z
  pred : NoPred h
  succ : NoSucc h
  left_min : dim h 5 = 3
  right_min : dim (revOp h) 5 = 3
  degree_four : hilb h 4 = 14
  degree_five : hilb h 5 = 16 ∨ hilb h 5 = 17
  left_plane : finrank ℂ (D h 4 z) = 8
  right_plane : finrank ℂ (D (revOp h) 4 z) = 8
  left_range : LinearMap.range (cut h 3 z) = D h 3 z
  right_range : LinearMap.range (cut (revOp h) 3 z) = D (revOp h) 3 z

theorem abc_profile (A : Square h z) (hf : IsFF1DOpenQ h 14) : ABCProfile h z := by
  obtain ⟨hp,hs,hl,hr⟩ := abc_square A hf
  obtain ⟨hu,hv⟩ := abc_fourth A hf
  obtain ⟨h₁,h₂⟩ := abc_ranges A hf
  refine ⟨abc_only_square A hf,hp,hs,hl,hr,A.bounds.g4,?_,hu,hv,h₁,h₂⟩
  have hh := hilb_growth h 4
  simp only [Nat.reduceAdd,A.bounds.g4,hl] at hh
  have ht := A.bounds.g5
  omega

theorem abc_profiles (F : FinCase h) (hg : hilb h 3 = 10) (hf : IsFF1DOpenQ h 14) :
    ∃ z, ABCProfile h z ∧ ABCProfile (revOp h) z := by
  obtain ⟨z,A⟩ := F.ten_square hg
  exact ⟨z,abc_profile A hf,abc_profile A.reverse ((isFF1DOpenQ_revOp_iff _ _).mpr hf)⟩

end
end G10
end QR3
end PU2
