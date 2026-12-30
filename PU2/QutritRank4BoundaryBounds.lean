module

public import PU2.QutritRank4BoundaryCore

@[expose] public section


/-!
# Cutoff arithmetic at a vanishing fourth restriction

We retain both directions of the chain. The joint slice estimate uses
the range of the *same* cut one degree earlier. A bound on the third
restricted dimension is not a separate input for the two low strata.
-/

namespace PU2
namespace QBoundary

open scoped BigOperators Matrix

noncomputable section

variable {d : ℕ}

/-- Forget the finite tuple wrapping of a pair. -/
def asPair (h : TwoQuditOp d) :
    GroundSpace1DOpenQ h 2 →ₗ[ℂ] TwoQudit d where
  toFun Φ p := Φ.val ![p.1,p.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma asPair_injective (h : TwoQuditOp d) : Function.Injective (asPair h) := by
  intro Φ Ψ he
  apply Subtype.ext
  funext t
  have ht : (![t 0,t 1] : Fin 2 → Fin d) = t := by funext i; fin_cases i <;> rfl
  have hv := congrFun he (t 0,t 1)
  change Φ.val ![t 0,t 1] = Ψ.val ![t 0,t 1] at hv
  rwa [ht] at hv

lemma asPair_mem (h : TwoQuditOp d) (Φ : GroundSpace1DOpenQ h 2) :
    asPair h Φ ∈ opKerQ h := by
  by_cases hd : d = 0
  · subst d
    change h *ᵥ asPair h Φ = 0
    exact funext fun p => Fin.elim0 p.1
  let i : Fin d := ⟨0,by omega⟩
  have he := ((applyTwoSiteQ_eq_zero_iff h (by decide : (0 : Fin 2) ≠ 1) Φ.val).mp
    (Φ.2 0 (by decide))) ![i,i]
  have eq : asPair h Φ = sliceQ Φ.val 0 1 ![i,i] := by
    ext ⟨a,b⟩
    change Φ.val ![a,b] = Φ.val (setTwoQ _ _ _ _ _)
    apply congrArg Φ.val
    funext k
    fin_cases k <;> simp [setTwoQ]
  exact eq.symm ▸ he

lemma asPair_range (h : TwoQuditOp d) :
    LinearMap.range (asPair h) = opKerQ h := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨Φ,rfl⟩
    exact asPair_mem h Φ
  · rw [LinearMap.finrank_range_of_inj (asPair_injective h),
      finrank_groundSpace1DOpenQ_two_eq_opKerQ]

/-- The whole space of last slices of cubic ground tensors embeds in the
image of first contraction whenever the next first contraction is onto. -/
theorem slice_span_le (h : TwoQuditOp d) (z : Qudit d)
    (hs : Function.Surjective (cut h 3 z)) :
    sliceSpanL3 h ≤ (LinearMap.range (cut h 2 z)).map (asPair h) := by
  rw [sliceSpanL3, Submodule.span_le]
  rintro _ ⟨Φ,hΦ,c,rfl⟩
  let ψ : GroundSpace1DOpenQ h 3 := ⟨Φ,hΦ⟩
  refine ⟨dropLast h 2 c ψ, dropLast_range_le h 2 z hs c
    (LinearMap.mem_range_self _ _), ?_⟩
  funext p
  change Φ (Fin.snoc ![p.1,p.2] c) = Φ ![p.1,p.2,c]
  congr 1
  funext i
  fin_cases i <;> rfl

lemma cut_surjective_of_plateau (h : TwoQuditOp d) (n : ℕ) {z : Qudit d}
    (hd : D h (n+1) z = ⊥)
    (hge : Module.finrank ℂ (GroundSpace1DOpenQ h n) ≤
      Module.finrank ℂ (GroundSpace1DOpenQ h (n+1))) :
    Function.Surjective (cut h n z) := by
  have hr := cut_rank_nullity h n z
  rw [hd, finrank_bot, add_zero] at hr
  apply LinearMap.range_eq_top.mp
  exact Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) (hge.trans hr.ge))

theorem slice_span_cost (h : TwoQuditOp d) (hd : dim h 4 = 0)
    (hge : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤
      Module.finrank ℂ (GroundSpace1DOpenQ h 4)) :
    Module.finrank ℂ (sliceSpanL3 h) + dim h 3 ≤
      Module.finrank ℂ (GroundSpace1DOpenQ h 3) := by
  obtain ⟨z,hz⟩ := (dim_zero_iff h 4).mp hd
  have hs := cut_surjective_of_plateau h 3 hz hge
  have hl := Submodule.finrank_mono (slice_span_le h z hs)
  have hm := hl.trans (Submodule.finrank_map_le _ _)
  have hr := cut_rank_nullity h 2 z
  have hg := dim_le h 3 z
  simp only [Nat.reduceAdd] at hr
  omega

/-- Vanishing at length four gives the sharp seven-site implication
on the cubic dimension four stratum. -/
theorem four_of_zero (h : TwoQuditOp 3)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 4)
    (hd : dim h 4 = 0) (hf : IsFF1DOpenQ h 7) :
    ∀ L, IsFF1DOpenQ h L := by
  by_cases hlt : Module.finrank ℂ (GroundSpace1DOpenQ h 4) <
      Module.finrank ℂ (GroundSpace1DOpenQ h 3)
  · exact cutoff h (m := 4) (by decide) hd (by omega) hf
  · have hs := slice_span_cost h hd (le_of_not_gt hlt)
    apply subKernelPQ_dim_le_four_ff h 0 1 _ hf
    rw [subKernelPQ_zero_one_eq_sliceSpanL3]
    omega

theorem five_of_zero (h : TwoQuditOp 3)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 5)
    (hd : dim h 4 = 0) (hf : IsFF1DOpenQ h 8) :
    ∀ L, IsFF1DOpenQ h L := by
  by_cases hz : dim h 3 = 0
  · exact cutoff h (m := 3) (by decide) hz (by omega) hf
  by_cases hlt : Module.finrank ℂ (GroundSpace1DOpenQ h 4) <
      Module.finrank ℂ (GroundSpace1DOpenQ h 3)
  · exact cutoff h (m := 4) (by decide) hd (by omega) hf
  · have hs := slice_span_cost h hd (le_of_not_gt hlt)
    apply subKernelPQ_dim_le_four_ff h 0 1 _ (isFF1DOpenQ_mono (by decide) hf)
    rw [subKernelPQ_zero_one_eq_sliceSpanL3]
    omega

lemma six_of_zero (h : TwoQuditOp 3)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 6)
    (hd : dim h 4 = 0) (hf : IsFF1DOpenQ h 10) :
    ∀ L, IsFF1DOpenQ h L := by
  have h4 := growth_bound_generic h 3
  simp only [Nat.reduceAdd] at h4
  exact cutoff h (m := 4) (by decide) hd (by omega) hf

/-- The orientation of the successful boundary can be chosen separately
for each interaction. -/
def EitherZero (h : TwoQuditOp d) (j : ℕ) : Prop :=
  dim h j = 0 ∨ dim (revOp h) j = 0

theorem four_of_either (h : TwoQuditOp 3)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 4)
    (hd : EitherZero h 4) (hf : IsFF1DOpenQ h 7) :
    ∀ L, IsFF1DOpenQ h L := by
  rcases hd with h₁ | h₂
  · exact four_of_zero h hg h₁ hf
  intro L
  rw [← isFF1DOpenQ_revOp_iff]
  exact four_of_zero (revOp h) (by rw [finrank_gs_revOp_b4]; exact hg) h₂
    ((isFF1DOpenQ_revOp_iff h 7).mpr hf) L

theorem five_of_either (h : TwoQuditOp 3)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 5)
    (hd : EitherZero h 4) (hf : IsFF1DOpenQ h 8) :
    ∀ L, IsFF1DOpenQ h L := by
  rcases hd with h₁ | h₂
  · exact five_of_zero h hg h₁ hf
  intro L
  rw [← isFF1DOpenQ_revOp_iff]
  exact five_of_zero (revOp h) (by rw [finrank_gs_revOp_b4]; exact hg) h₂
    ((isFF1DOpenQ_revOp_iff h 8).mpr hf) L

theorem six_of_either (h : TwoQuditOp 3)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 6)
    (hd : EitherZero h 4) (hf : IsFF1DOpenQ h 10) :
    ∀ L, IsFF1DOpenQ h L := by
  rcases hd with h₁ | h₂
  · exact six_of_zero h hg h₁ hf
  intro L
  rw [← isFF1DOpenQ_revOp_iff]
  exact six_of_zero (revOp h) (by rw [finrank_gs_revOp_b4]; exact hg) h₂
    ((isFF1DOpenQ_revOp_iff h 10).mpr hf) L


/-- The late end test needed for length eight. The parameter N denotes
the surviving length. All dimensions refer to the original operator. -/
def SmallEnd (h : TwoQuditOp d) (N : ℕ) : Prop :=
  IsFF1DOpenQ h N ∧
    Module.finrank ℂ (GroundSpace1DOpenQ h (N-1)) = 2 ∧
    Module.finrank ℂ (GroundSpace1DOpenQ h (N-2)) ≤ 4

/-- The only remaining profile at eight sites if both end tests fail. -/
def DescentProfile (h : TwoQuditOp d) : Prop :=
  Module.finrank ℂ (GroundSpace1DOpenQ h 4) = 6 ∧
  Module.finrank ℂ (GroundSpace1DOpenQ h 5) = 5 ∧
  Module.finrank ℂ (GroundSpace1DOpenQ h 6) = 4 ∧
  Module.finrank ℂ (GroundSpace1DOpenQ h 7) = 3 ∧
  (Module.finrank ℂ (GroundSpace1DOpenQ h 8) = 1 ∨
    Module.finrank ℂ (GroundSpace1DOpenQ h 8) = 2) ∧
  Module.finrank ℂ (GroundSpace1DOpenQ h 9) = 0

lemma strict_of_len (h : TwoQuditOp d) {m n j : ℕ}
    (hm : 2 ≤ m) (hmj : m ≤ j) (hjn : j ≤ n) (hd : dim h m = 0)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hp : IsFF1DOpenQ h n) :
    Module.finrank ℂ (GroundSpace1DOpenQ h (j+1)) <
      Module.finrank ℂ (GroundSpace1DOpenQ h j) :=
  strict_drop h (hm.trans hmj) (dim_zero_of_le h hm hmj hd) hn
    (isFF1DOpenQ_mono hjn hp)

/-- The arithmetic reduction has no hypotheses about product paths
or evaluation ranks. -/
theorem alternatives_at_eight (h : TwoQuditOp d)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 6)
    (hd : dim h 4 = 0) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hf : IsFF1DOpenQ h 8) :
    SmallEnd h 8 ∨ SmallEnd h 9 ∨ DescentProfile h := by
  have h4 : Module.finrank ℂ (GroundSpace1DOpenQ h 4) ≤ 6 := by
    have := growth_bound_generic h 3
    change Module.finrank ℂ (GroundSpace1DOpenQ h 4) ≤
      Module.finrank ℂ (GroundSpace1DOpenQ h 3) + dim h 4 at this
    omega
  have he (j : ℕ) (hj : 4 ≤ j) (hj' : j ≤ 8) :=
    strict_of_len h (m := 4) (by decide) hj hj' hd hn hf
  have h45 := he 4 (by decide) (by decide)
  have h56 := he 5 (by decide) (by decide)
  have h67 := he 6 (by decide) (by decide)
  have h78 := he 7 (by decide) (by decide)
  have h89 := he 8 (by decide) (by decide)
  simp only [Nat.reduceAdd] at h45 h56 h67 h78 h89
  have hp := (isFF1DOpenQ_iff_finrank_pos h 8).mp hf
  by_cases hs : Module.finrank ℂ (GroundSpace1DOpenQ h 7) = 2
  · exact Or.inl ⟨hf,hs,show Module.finrank ℂ (GroundSpace1DOpenQ h 6) ≤ 4 by omega⟩
  by_cases hf9 : IsFF1DOpenQ h 9
  · have h9 := (isFF1DOpenQ_iff_finrank_pos h 9).mp hf9
    exact Or.inr (Or.inl ⟨hf9,
      show Module.finrank ℂ (GroundSpace1DOpenQ h 8) = 2 by omega,
      show Module.finrank ℂ (GroundSpace1DOpenQ h 7) ≤ 4 by omega⟩)
  rw [isFF1DOpenQ_iff_finrank_pos] at hf9
  right
  right
  unfold DescentProfile
  omega

lemma dim_three_at_plateau (h : TwoQuditOp 3)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 6)
    (hd : dim h 4 = 0)
    (h4 : Module.finrank ℂ (GroundSpace1DOpenQ h 4) = 6)
    (hf : IsFF1DOpenQ h 7) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hk : Module.finrank ℂ (opKerQ h) = 5) :
    dim h 3 = 1 := by
  have hlo : 1 ≤ dim h 3 := by
    have hl := growth_bound_generic h 2
    rw [finrank_groundSpace1DOpenQ_two_eq_opKerQ, hk] at hl
    simp only [Nat.reduceAdd] at hl
    omega
  have hcost := slice_span_cost h hd (by omega)
  by_contra! hne
  apply hn
  apply subKernelPQ_dim_le_four_ff h 0 1 _ hf
  rw [subKernelPQ_zero_one_eq_sliceSpanL3]
  omega

/-- A useful version of the reduction without a finite-death assumption
in any individual algebraic branch. -/
theorem rank_four_eight_alternatives (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 5) (hf : IsFF1DOpenQ h 8)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hd : dim h 4 = 0) :
    Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 6 ∧
      (SmallEnd h 8 ∨ SmallEnd h 9 ∨
        (DescentProfile h ∧ dim h 3 = 1)) := by
  have hw := qutrit_rank_four_cubic_window h hk (isFF1DOpenQ_mono (by decide) hf) hn
  have h6 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 6 := by
    by_contra hne
    exact hn (five_of_zero h (by omega) hd hf)
  refine ⟨h6, ?_⟩
  rcases alternatives_at_eight h h6.le hd hn hf with hs | hs | hs
  · exact Or.inl hs
  · exact Or.inr (Or.inl hs)
  · exact Or.inr (Or.inr ⟨hs, dim_three_at_plateau h h6 hd hs.1
      (isFF1DOpenQ_mono (by decide) hf) hn hk⟩)


/-- With the fourth restriction known, a six-dimensional cubic is the
only way the original eight-site target can still fail. This statement
does not specify which orientation supplied the restriction. -/
theorem cubic_six_of_either (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hd : EitherZero h 4) (hf : IsFF1DOpenQ h 8)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 6 ∧
    5 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 4) ∧
    Module.finrank ℂ (GroundSpace1DOpenQ h 4) ≤ 6 ∧
    ¬ IsFF1DOpenQ h 10 := by
  have hw := qutrit_rank_four_cubic_window h hk (isFF1DOpenQ_mono (by decide) hf) hn
  have h6 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 6 := by
    by_contra hne
    exact hn (five_of_either h (by omega) hd hf)
  refine ⟨h6, ?_, ?_, fun hf10 => hn (six_of_either h h6.le hd hf10)⟩
  · by_contra! hlt
    apply hn
    rcases hd with h₁ | h₂
    · exact cutoff h (m := 4) (by decide) h₁ (by omega) hf
    · intro L
      rw [← isFF1DOpenQ_revOp_iff]
      exact cutoff (revOp h) (m := 4) (by decide) h₂
        (by rw [finrank_gs_revOp_b4]; omega) ((isFF1DOpenQ_revOp_iff h 8).mpr hf) L
  · rcases hd with h₁ | h₂
    · exact (growth_bound_generic h 3).trans (by rw [h₁, h6])
    · rw [← finrank_gs_revOp_b4]
      exact (growth_bound_generic (revOp h) 3).trans
        (by rw [h₂, finrank_gs_revOp_b4, h6])

end
end QBoundary
end PU2
