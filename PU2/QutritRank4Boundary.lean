module

public import PU2.QutritRank4WordTests

@[expose] public section


/-!
# The final boundary contradiction for rank four

On a fourth word starting in Y the cuts by β and then α are jointly
faithful. The two degree-four identities force the remaining pair
into the line tb. Thus the fourth restriction has dimension at most
one, whereas survival to length eight would require at least two.
This finishes the incident case, the one-sided case having already
been proved by the general boundary argument.
-/

namespace PU2
namespace QBranch
namespace LowerData

open QFront QBoundary QWord
open scoped BigOperators Matrix

noncomputable section
variable {h : TwoQuditOp 3}

lemma alpha_beta (L : LowerData h) : LinearIndependent ℂ ![L.D.α,L.D.β] := by
  apply li_of_not_smul L.D.S.α_ne
  intro c hc
  have hh := L.D.βb
  change c • L.D.α = L.D.β at hc
  rw [← hc,ev_comm,map_smul,ev_comm L.D.b L.D.α,L.D.αb,smul_zero] at hh
  exact zero_ne_one hh

lemma t_dead (L : LowerData h) (n : ℕ) : fiber h (n+3) L.D.t = ⊥ :=
  fiber_one_step h L.D.ht L.D.t_succ.le L.D.hb L.no_b n

lemma joint_dead (L : LowerData h) (n : ℕ) : joint h (n+3) L.D.α L.D.β = ⊥ :=
  joint_of_fiber L.D.ht L.D.αt L.D.βt L.alpha_beta (L.t_dead n)

lemma both_zero (L : LowerData h) {n : ℕ} {Φ : GS h (n+3)}
    (ha : Φ ∈ QBoundary.D h (n+3) L.D.α) (hb : Φ ∈ QBoundary.D h (n+3) L.D.β) :
    Φ = 0 := by
  have hj : Φ ∈ joint h (n+3) L.D.α L.D.β := ⟨ha,hb⟩
  rwa [L.joint_dead,Submodule.mem_bot] at hj

def remPair (L : LowerData h) : GS h 4 →ₗ[ℂ] Pair :=
  (asPair h).comp ((cut h 2 L.D.α).comp (cut h 3 L.D.β))

lemma rem_eval (L : LowerData h) (Φ : GS h 4) :
    L.remPair Φ = asPair h (cut h 2 L.D.α (cut h 3 L.D.β Φ)) := rfl

lemma rem_faithful (L : LowerData h) {Φ : GS h 4}
    (hm : Φ ∈ QBoundary.D h 4 L.D.α) (he : L.remPair Φ = 0) : Φ = 0 := by
  have hx : cut h 2 L.D.α (cut h 3 L.D.β Φ) = 0 := by
    apply asPair_injective
    rw [map_zero]
    exact he
  have hb : cut h 3 L.D.β Φ = 0 := L.both_zero (n := 0)
    (LinearMap.mem_ker.mpr hx) ((L.D.beta_square L.eqB).cut_D Φ)
  exact L.both_zero (n := 1) hm (LinearMap.mem_ker.mpr hb)

lemma rem_first_zero (L : LowerData h) (Φ : GS h 4) :
    firstEval L.D.α (L.remPair Φ) = 0 := by
  rw [rem_eval]
  exact (first_iff _ _).mp ((L.D.alpha_square L.eqA).cut_D (cut h 3 L.D.β Φ))

lemma rem_last_zero (L : LowerData h) (Φ : GS h 4) :
    firstEval L.D.β (L.remPair Φ) = 0 :=
  L.D.zero_left (L.remaining_strict Φ)

lemma rem_middle_line (L : LowerData h) (Φ : GS h 4) :
    firstEval L.D.τ (L.remPair Φ) ∈ ray L.D.b :=
  L.remaining_row Φ

lemma rem_line (L : LowerData h) (Φ : GS h 4) :
    L.remPair Φ ∈ Submodule.span ℂ {tensorVecQ L.D.t L.D.b} := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (L.rem_middle_line Φ)
  apply Submodule.mem_span_singleton.mpr
  refine ⟨c,?_⟩
  conv_rhs => rw [L.D.row_expansion (L.remPair Φ)]
  rw [L.rem_first_zero,L.rem_last_zero,tensor_zero_r,tensor_zero_r,zero_add,add_zero,
    ← hc,tensor_scale_right]

lemma rem_rank (L : LowerData h) : Module.finrank ℂ (LinearMap.range L.remPair) ≤ 1 := by
  have he : LinearMap.range L.remPair ≤ Submodule.span ℂ {tensorVecQ L.D.t L.D.b} := by
    rintro _ ⟨Φ,rfl⟩
    exact L.rem_line Φ
  have hr := Submodule.finrank_mono he
  rwa [finrank_span_singleton (tensor_ne_zero L.D.ht L.D.hb)] at hr

lemma rem_bound (L : LowerData h) : Module.finrank ℂ (QBoundary.D h 4 L.D.α) ≤ 1 := by
  let S := QBoundary.D h 4 L.D.α
  have h0 : S ⊓ LinearMap.ker L.remPair = ⊥ := by
    apply le_antisymm _ bot_le
    rintro Φ ⟨hm,he⟩
    exact L.rem_faithful hm (LinearMap.mem_ker.mp he)
  have he := rank_map_ker S L.remPair
  rw [h0,finrank_bot,add_zero] at he
  have hr : S.map L.remPair ≤ LinearMap.range L.remPair :=
    by rintro _ ⟨Φ,_,rfl⟩; exact LinearMap.mem_range_self _ _
  exact he.ge.trans ((Submodule.finrank_mono hr).trans L.rem_rank)

theorem fourth_le_four (L : LowerData h) :
    Module.finrank ℂ (GroundSpace1DOpenQ h 4) ≤ 4 := by
  have hh := L.D.Y_count L.eqA 2
  simp only [Nat.reduceAdd] at hh
  exact hh.ge.trans (Nat.add_le_add (L.D.Y_cubic_le L.eqA) L.rem_bound)

theorem impossible_eight (L : LowerData h) : ¬ IsFF1DOpenQ h 8 := by
  intro hf
  exact (by decide : ¬ 2 ≤ 1) ((L.C_four_le hf).trans L.rem_bound)

end
end LowerData

/-- No rank-four qutrit kernel with finite failure survives eight sites. -/
theorem no_eight_of_finite {h : TwoQuditOp 3}
    (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) : ¬ IsFF1DOpenQ h 8 := by
  intro hf
  obtain ⟨L⟩ := LowerData.exists_of_eight hk hn hf
  exact L.impossible_eight hf

theorem no_seven_of_four {h : TwoQuditOp 3}
    (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 4) : ¬ IsFF1DOpenQ h 7 :=
  fun hf => hn (qutrit_dimK_five_g3_le_four_cutoff_seven h hk hg.le hf)

end QBranch

/-- The four-dimensional cubic stratum admits a seven-site test. -/
theorem qutrit_dimK_five_g3_four_1d_open_cutoff_upper (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 4)
    (hf : IsFF1DOpenQ h 7) : ∀ L, IsFF1DOpenQ h L :=
  qutrit_dimK_five_g3_le_four_cutoff_seven h hk hg.le hf

theorem qutrit_dimK_five_g3_five_1d_open_cutoff_upper (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 5)
    (hf : IsFF1DOpenQ h 8) : ∀ L, IsFF1DOpenQ h L :=
  qutrit_dimK_five_g3_le_five_cutoff_eight h hk hg.le hf

theorem qutrit_dimK_five_g3_six_1d_open_cutoff_upper (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 5)
    (_hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 6)
    (hf : IsFF1DOpenQ h 8) : ∀ L, IsFF1DOpenQ h L := by
  by_contra hn
  exact QBranch.no_eight_of_finite hk hn hf


namespace QBoundary
open QBranch

/-- Ground-space and word-algebra versions of death at exactly one
specified degree. -/
lemma not_ff_iff_zero {d : ℕ} (h : TwoQuditOp d) (n : ℕ) :
    ¬ IsFF1DOpenQ h n ↔ Module.finrank ℂ (GroundSpace1DOpenQ h n) = 0 := by
  rw [isFF1DOpenQ_iff_finrank_pos,not_lt,nonpos_iff_eq_zero]

lemma not_ff_iff_quotient_zero {d : ℕ} (h : TwoQuditOp d) (n : ℕ) :
    ¬ IsFF1DOpenQ h n ↔ Module.finrank ℂ (QuadAlg (rowSpaceQ h) n) = 0 := by
  rw [not_ff_iff_zero,finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]

lemma zero_propagates {d : ℕ} (h : TwoQuditOp d) {m n : ℕ} (hle : m ≤ n)
    (hm : Module.finrank ℂ (GroundSpace1DOpenQ h m) = 0) :
    Module.finrank ℂ (GroundSpace1DOpenQ h n) = 0 := by
  rw [← not_ff_iff_zero] at hm ⊢
  exact fun hn => hm (isFF1DOpenQ_mono hle hn)

lemma finite_cubic_range {h : TwoQuditOp 3} (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    3 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3) ∧
      Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 6 := by
  constructor
  · rw [finrank_g3_eq_three_add_dual h hk]
    exact Nat.le_add_right _ _
  · by_contra! he
    exact hn (qutrit_dimK_five_g3_ge_seven_ff h hk he)

/-- The dimension-sensitive test is the smaller of eight and g₃+3.
The high cubic stratum permits every length even without this test. -/
noncomputable def testLength (h : TwoQuditOp 3) : ℕ :=
  min 8 (Module.finrank ℂ (GroundSpace1DOpenQ h 3) + 3)

lemma testLength_le (h : TwoQuditOp 3) : testLength h ≤ 8 := min_le_left _ _

lemma testLength_ge (h : TwoQuditOp 3) (hk : Module.finrank ℂ (opKerQ h) = 5) :
    6 ≤ testLength h := by
  unfold testLength
  rw [finrank_g3_eq_three_add_dual h hk]
  omega

theorem test_complete (h : TwoQuditOp 3) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hf : IsFF1DOpenQ h (testLength h)) : ∀ L, IsFF1DOpenQ h L := by
  by_contra hn
  obtain ⟨h₁,h₂⟩ := finite_cubic_range hk hn
  unfold testLength at hf
  by_cases h3 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 3
  · exact hn (qutrit_dimK_five_g3_three_1d_open_cutoff_upper h hk h3
      (isFF1DOpenQ_mono (by omega) hf))
  by_cases h4 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 4
  · exact hn (qutrit_dimK_five_g3_four_1d_open_cutoff_upper h hk h4
      (isFF1DOpenQ_mono (by omega) hf))
  exact no_eight_of_finite hk hn (isFF1DOpenQ_mono (by omega) hf)

theorem finite_death (h : TwoQuditOp 3) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    Module.finrank ℂ (GroundSpace1DOpenQ h (testLength h)) = 0 :=
  (not_ff_iff_zero _ _).mp (fun hf => hn (test_complete h hk hf))

theorem finite_death_algebra (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 5) (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    Module.finrank ℂ (QuadAlg (rowSpaceQ h) (testLength h)) = 0 :=
  (not_ff_iff_quotient_zero _ _).mp (fun hf => hn (test_complete h hk hf))

theorem finite_tail (h : TwoQuditOp 3) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) {n : ℕ} (hle : testLength h ≤ n) :
    Module.finrank ℂ (GroundSpace1DOpenQ h n) = 0 :=
  zero_propagates h hle (finite_death h hk hn)

theorem iff_test (h : TwoQuditOp 3) (hk : Module.finrank ℂ (opKerQ h) = 5) :
    (∀ L, IsFF1DOpenQ h L) ↔ IsFF1DOpenQ h (testLength h) :=
  ⟨fun he => he _,test_complete h hk⟩

theorem iff_eight (h : TwoQuditOp 3) (hk : Module.finrank ℂ (opKerQ h) = 5) :
    (∀ L, IsFF1DOpenQ h L) ↔ IsFF1DOpenQ h 8 :=
  ⟨fun he => he _,fun hf => test_complete h hk (isFF1DOpenQ_mono (testLength_le h) hf)⟩

theorem stable_eight (h : TwoQuditOp 3) (hk : Module.finrank ℂ (opKerQ h) = 5)
    {n : ℕ} (hn : 8 ≤ n) : IsFF1DOpenQ h n ↔ IsFF1DOpenQ h 8 :=
  ⟨isFF1DOpenQ_mono hn,fun hf => (iff_eight h hk).mpr hf n⟩

theorem iff_dual_cubic_test (h : TwoQuditOp 3) (hk : Module.finrank ℂ (opKerQ h) = 5) :
    (∀ L, IsFF1DOpenQ h L) ↔ IsFF1DOpenQ h
      (min 8 (6 + Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp h) 3))) := by
  have he : testLength h =
      min 8 (6 + Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp h) 3)) := by
    rw [testLength,finrank_g3_eq_three_add_dual h hk]
    omega
  rw [← he]
  exact iff_test h hk

theorem finite_seven_range {h : TwoQuditOp 3} (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hf : IsFF1DOpenQ h 7) :
    Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 5 ∨
      Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 6 := by
  have hl := (finite_cubic_range hk hn).2
  have hh : ¬ Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 4 :=
    fun he => hn (qutrit_dimK_five_g3_le_four_cutoff_seven h hk he hf)
  omega

theorem finite_seven_dual_range {h : TwoQuditOp 3} (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hf : IsFF1DOpenQ h 7) :
    Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp h) 3) = 2 ∨
      Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp h) 3) = 3 := by
  have hh := finite_seven_range hk hn hf
  rw [finrank_g3_eq_three_add_dual h hk] at hh
  omega

theorem finite_seven_boundary {h : TwoQuditOp 3} (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hf : IsFF1DOpenQ h 7)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 5) :
    EitherZero h 4 := by
  by_cases hp : NoPred h
  · exact Or.inl (fourth_zero hp hk hn)
  by_cases hs : NoSucc h
  · exact Or.inr (fourth_zero_rev hs hk hn)
  obtain ⟨P⟩ := branch_pair_of_both hn hp hs
  by_cases hi : P.a ∈ P.X
  · obtain ⟨T⟩ := Triangle.make hi
    obtain ⟨S⟩ := T.sides hk hn
    obtain ⟨ha,hb⟩ := S.planes_of_seven hg hf
    exact (Balanced.mk T S ha hb).boundary_either
  exact (P.disjoint_bounds hk hn hi).1

theorem finite_seven_five {h : TwoQuditOp 3} (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hf : IsFF1DOpenQ h 7)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 5) :
    4 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 4) ∧
      Module.finrank ℂ (GroundSpace1DOpenQ h 4) ≤ 5 := by
  have he := finite_seven_boundary hk hn hf hg.le
  constructor
  · by_contra! hlt
    rcases he with he|he
    · exact hn (cutoff h (m := 4) (by decide) he (by omega) hf)
    · exact not_all_rev hn (cutoff (revOp h) (m := 4) (by decide) he
        (by rw [finrank_gs_revOp_b4]; omega) ((isFF1DOpenQ_revOp_iff h 7).mpr hf))
  · rcases he with he|he
    · exact (growth_bound_generic h 3).trans (by rw [he,hg])
    · rw [← finrank_gs_revOp_b4]
      exact (growth_bound_generic (revOp h) 3).trans (by rw [he,finrank_gs_revOp_b4,hg])

/-- The seven-site test suffices if the dual cubic has dimension at most one. -/
theorem dual_one_seven {h : TwoQuditOp 3} (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hd : Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp h) 3) ≤ 1)
    (hf : IsFF1DOpenQ h 7) : ∀ L, IsFF1DOpenQ h L :=
  (iff_dual_cubic_test h hk).mpr (isFF1DOpenQ_mono (by omega) hf)

end QBoundary
end PU2
