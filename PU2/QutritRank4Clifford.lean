module

public import PU2.QutritRank4TwistedTests

@[expose] public section


/-!
# The product-free obstruction and the one-sided boundary theorem

For a common twist G, the subspace of allowed pairs whose simultaneous
transform is still allowed contains all twisted alternating pairs.
One pencil adds a pulled-back conic pair. A second pencil supplies
another pair independent modulo the alternating pairs. Thus G on both
sites preserves the whole five-dimensional kernel. One allowed product
can now be continued indefinitely.

The calculation is linear, including the step that handles repeated
zeros in the alternative description by a quartic. There is no need to
separate those zeros or to choose a square-free polynomial.
-/

namespace PU2
namespace QBranch
open scoped BigOperators Matrix
open QPoly QBoundary
noncomputable section
variable {h : TwoQuditOp 3} {z : V} {G : V ≃ₗ[ℂ] V}

/-- Simultaneous action on a pair, specified by its two site maps. -/
def actPair (A B : V →ₗ[ℂ] V) : Pair →ₗ[ℂ] Pair :=
  ∑ i : Fin 3, (makeRight (A (unitV i))).comp (B.comp (rowAt i))

lemma row_tensor (x y : V) (i : Fin 3) : rowAt i (tensorVecQ x y) = x i • y := rfl

lemma actPair_eval (A B : V →ₗ[ℂ] V) (M : Pair) :
    actPair A B M = ∑ i, tensorVecQ (A (unitV i)) (B (rowAt i M)) := by
  rw [actPair,LinearMap.sum_apply]
  rfl

lemma actPair_tensor (A B : V →ₗ[ℂ] V) (x y : V) :
    actPair A B (tensorVecQ x y) = tensorVecQ (A x) (B y) := by
  rw [actPair_eval]
  calc
    _ = ∑ i : Fin 3, makeLeft (B y) (A (x i • unitV i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [row_tensor,map_smul,map_smul,tensor_scale_right,map_smul]
      rfl
    _ = _ := by rw [← map_sum,← map_sum,unit_exp]; rfl

lemma actPair_ext (A B : Pair →ₗ[ℂ] Pair)
    (he : ∀ x y, A (tensorVecQ x y) = B (tensorVecQ x y)) : A = B := by
  apply LinearMap.ext
  intro M
  have hh : M = ∑ i, tensorVecQ (unitV i) (rowAt i M) := by
    funext p
    simp [Finset.sum_apply,unitV,tensorVecQ,rowAt,Pi.single_apply]
  rw [hh,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => he _ _

def onBoth (G : V ≃ₗ[ℂ] V) := actPair G.toLinearMap G.toLinearMap

lemma both_tensor (G : V ≃ₗ[ℂ] V) (x y : V) :
    onBoth G (tensorVecQ x y) = tensorVecQ (G x) (G y) :=
  actPair_tensor _ _ _ _

lemma both_alt (G : V ≃ₗ[ℂ] V) (x y : V) : onBoth G (alt G x y) = alt G (G x) (G y) := by
  rw [alt,map_sub,both_tensor,both_tensor]
  rfl

lemma both_pulled (H : Grid h z) (G : V ≃ₗ[ℂ] V) :
    onBoth G (H.pulled G) = conePair G H.e := by
  rw [Grid.pulled,map_sub,both_tensor,both_tensor,G.apply_symm_apply,G.apply_symm_apply]
  rfl

def preserved (h : TwoQuditOp 3) (G : V ≃ₗ[ℂ] V) :=
  opKerQ h ⊓ (opKerQ h).comap (onBoth G)

lemma preserved_le (h : TwoQuditOp 3) (G : V ≃ₗ[ℂ] V) : preserved h G ≤ opKerQ h :=
  inf_le_left

lemma preserved_alt (hg : Twist h G) : alternating G ≤ preserved h G := by
  apply alt_le
  intro x y
  exact ⟨hg x y,Submodule.mem_comap.mpr ((both_alt G x y).symm ▸ hg (G x) (G y))⟩

lemma preserved_pulled (H : Grid h z) (hg : Twist h G) (hp : NoPred h)
    (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hr : Module.finrank ℂ (pencil h z) = 2)
    {M : Pair} (hm : M ∈ opKerQ h) (he : qtest G z M ≠ 0) :
    H.pulled G ∈ preserved h G ∧ qtest G z (H.pulled G) = 0 := by
  obtain ⟨h₁,h₂⟩ := H.pulled_mem hg hk hr hm he
  refine ⟨⟨h₁,Submodule.mem_comap.mpr ?_⟩,h₂⟩
  rw [both_pulled]
  exact hg.same_cone hp H

lemma more_preserved (hg : Twist h G) (hp : NoPred h)
    (hk : Module.finrank ℂ (opKerQ h) = 5) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hd : 2 ≤ dim h 3) {e : Frame} (he : conePair G e ∈ opKerQ h) :
    ∃ (f : Frame) (v : V), conePair G f ∈ preserved h G ∧
      qtest G v (conePair G f) = 0 ∧ qtest G v (conePair G e) ≠ 0 := by
  obtain ⟨v,hv,hr,⟨H⟩⟩ := grid_with hp hk hn hd (qtest_good G e)
  obtain ⟨hm,hz⟩ := preserved_pulled H hg hp hk hr he hv
  rw [H.pulled_cone] at hm hz
  exact ⟨_,v,hm,hz,hv⟩

/-- The second test separates the first conic pair from the second.
All alternating pairs have zero value at both tests. -/
lemma preserved_rank (hg : Twist h G)
    {e f : Frame} {w : V} (he : conePair G e ∈ preserved h G)
    (hf : conePair G f ∈ preserved h G)
    (hw : qtest G w (conePair G e) ≠ 0) (hw' : qtest G w (conePair G f) = 0) :
    5 ≤ Module.finrank ℂ (preserved h G) := by
  let S := preserved h G ⊓ LinearMap.ker (qtest G w)
  have hl : alternating G < S := by
    refine lt_of_le_of_ne (le_inf (preserved_alt hg) (qtest_zero _ _)) ?_
    intro hh
    have hf' : conePair G f ∈ S := ⟨hf,LinearMap.mem_ker.mpr hw'⟩
    obtain ⟨z,hz⟩ := qtest_cone_nonzero G f
    exact hz (LinearMap.mem_ker.mp (qtest_zero G z (hh.symm ▸ hf')))
  have ht : S < preserved h G := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro hh
    have he' : conePair G e ∈ S := hh.symm ▸ he
    exact hw (LinearMap.mem_ker.mp he'.2)
  have h₁ := Submodule.finrank_lt_finrank_of_lt hl
  have h₂ := Submodule.finrank_lt_finrank_of_lt ht
  have h₃ := alternating_rank G
  exact (show ∀ a b c : ℕ, a < b → b < c → 3 ≤ a → 5 ≤ c by omega) _ _ _ h₁ h₂ h₃

lemma preservation (hg : Twist h G) (hp : NoPred h)
    (hk : Module.finrank ℂ (opKerQ h) = 5) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hd : 2 ≤ dim h 3) {e : Frame} (he : conePair G e ∈ opKerQ h) :
    preserved h G = opKerQ h := by
  obtain ⟨f,_,hf,_,_⟩ := more_preserved hg hp hk hn hd he
  obtain ⟨g,_,hg',hg₀,hf₀⟩ := more_preserved hg hp hk hn hd ((preserved_le _ _) hf)
  have hr := preserved_rank hg hf hg' hf₀ hg₀
  exact Submodule.eq_of_le_of_finrank_eq (preserved_le _ _)
    (le_antisymm (Submodule.finrank_mono (preserved_le _ _)) (hk.le.trans hr))

lemma Twist.extend (hg : Twist h G) (he : preserved h G = opKerQ h)
    {x y : V} (hx : x ≠ 0) (hxy : tensorVecQ x y ∈ opKerQ h) :
    HasSucc h y := by
  have hh := hg.swap' hxy
  rw [← he] at hh
  have hm := Submodule.mem_comap.mp hh.2
  rw [both_tensor,G.apply_symm_apply] at hm
  exact ⟨G (G x),G.map_ne_zero_iff.mpr (G.map_ne_zero_iff.mpr hx),hm⟩

theorem Twist.ff (hg : Twist h G) (he : preserved h G = opKerQ h)
    (hk : Module.finrank ℂ (opKerQ h) = 5) : ∀ L, IsFF1DOpenQ h L := by
  obtain ⟨x,y,hx,hy,hxy⟩ := exists_rankOne_of_dimKer_gt (by decide) h (by rw [hk]; decide)
  let S := {v : V | v ≠ 0 ∧ HasSucc h v}
  apply ff_of_closed_vertices S ⟨x,hx,y,hy,hxy⟩ (fun _ h => h.1)
  rintro v ⟨hv,w,hw,hvw⟩
  exact ⟨w,⟨hw,hg.extend he hv hvw⟩,hvw⟩

/-- A persistent two-dimensional third boundary would give a
twisted alternating kernel with a continuing product graph. -/
theorem third_le_one (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) : dim h 3 ≤ 1 := by
  by_contra! hd
  obtain ⟨_,_,_,⟨H⟩⟩ := grid_with hp hk hn hd (good_cut h 3)
  exact hn (H.twist.ff (preservation H.twist hp hk hn hd H.cone) hk)

theorem fourth_zero (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) : dim h 4 = 0 :=
  fourth_zero_of_third_le_one hp hk hn (third_le_one hp hk hn)

theorem noPred_cutoff_eight (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hf : IsFF1DOpenQ h 8) : ∀ L, IsFF1DOpenQ h L := by
  by_contra hn
  exact hn (cutoff_of_fourth_zero hp hk (fourth_zero hp hk hn) hf)

theorem noPred_four_cutoff_seven (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 4)
    (hf : IsFF1DOpenQ h 7) : ∀ L, IsFF1DOpenQ h L := by
  by_contra hn
  exact hn (four_of_zero h hg (fourth_zero hp hk hn) hf)

lemma rev_rank (h : TwoQuditOp 3) (hk : Module.finrank ℂ (opKerQ h) = 5) :
    Module.finrank ℂ (opKerQ (revOp h)) = 5 := (finrank_opKerQ_revOp_b4 h).trans hk

/-- The third boundary in the reverse orientation. -/
theorem third_le_one_rev (hs : NoSucc h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) : dim (revOp h) 3 ≤ 1 :=
  third_le_one ((noPred_rev h).mpr hs) (rev_rank h hk) (not_all_rev hn)

theorem fourth_zero_rev (hs : NoSucc h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) : dim (revOp h) 4 = 0 :=
  fourth_zero ((noPred_rev h).mpr hs) (rev_rank h hk) (not_all_rev hn)

theorem noSucc_cutoff_eight (hs : NoSucc h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hf : IsFF1DOpenQ h 8) : ∀ L, IsFF1DOpenQ h L := by
  by_contra hn
  exact hn (cutoff_of_reverse_zero hs hk (fourth_zero_rev hs hk hn) hf)

theorem noSucc_four_cutoff_seven (hs : NoSucc h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 4)
    (hf : IsFF1DOpenQ h 7) : ∀ L, IsFF1DOpenQ h L := by
  by_contra hn
  exact hn (four_of_either h hg (Or.inr (fourth_zero_rev hs hk hn)) hf)


lemma actPair_comp (A B C D : V →ₗ[ℂ] V) :
    (actPair A B).comp (actPair C D) = actPair (A.comp C) (B.comp D) := by
  apply actPair_ext
  intro u v
  simp only [LinearMap.comp_apply,actPair_tensor]

lemma actPair_id : actPair LinearMap.id LinearMap.id = LinearMap.id := by
  apply actPair_ext
  intro u v
  rw [actPair_tensor]
  rfl

lemma both_inv (G : V ≃ₗ[ℂ] V) (M : Pair) : onBoth G.symm (onBoth G M) = M := by
  have he : G.symm.toLinearMap.comp G.toLinearMap = LinearMap.id :=
    LinearMap.ext fun _ => G.symm_apply_apply _
  rw [onBoth,onBoth,← LinearMap.comp_apply,actPair_comp,he,actPair_id,LinearMap.id_apply]

def bothEquiv (G : V ≃ₗ[ℂ] V) : Pair ≃ₗ[ℂ] Pair :=
  { onBoth G with
    invFun := onBoth G.symm
    left_inv := both_inv G
    right_inv := both_inv G.symm }

/-- Any five-space containing the twisted alternating tensors and
stable under the simultaneous action permits arbitrarily long chains. -/
theorem ff_of_twist_invariance (h : TwoQuditOp 3) (G : V ≃ₗ[ℂ] V)
    (hk : Module.finrank ℂ (opKerQ h) = 5) (hg : Twist h G)
    (hi : ∀ M ∈ opKerQ h, onBoth G M ∈ opKerQ h) : ∀ L, IsFF1DOpenQ h L :=
  hg.ff (le_antisymm (preserved_le h G) (fun M hm => ⟨hm,hi M hm⟩)) hk

theorem noPred_six_exact_third (hp : NoPred h)
    (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (h6 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 6) : dim h 3 = 1 := by
  have h₁ := growth_bound_generic h 2
  rw [finrank_groundSpace1DOpenQ_two_eq_opKerQ,hk,h6] at h₁
  have h₂ := third_le_one hp hk hn
  simp only [Nat.reduceAdd] at h₁
  omega

theorem noSucc_six_exact_third (hs : NoSucc h)
    (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (h6 : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 6) :
    dim (revOp h) 3 = 1 :=
  noPred_six_exact_third ((noPred_rev h).mpr hs) (rev_rank h hk) (not_all_rev hn)
    ((finrank_gs_revOp_b4 h 3).trans h6)

lemma one_sided_zero (ho : NoPred h ∨ NoSucc h)
    (hk : Module.finrank ℂ (opKerQ h) = 5) (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    EitherZero h 4 :=
  ho.imp (fun hp => fourth_zero hp hk hn) (fun hs => fourth_zero_rev hs hk hn)

lemma one_sided_cutoff (ho : NoPred h ∨ NoSucc h)
    (hk : Module.finrank ℂ (opKerQ h) = 5) (hf : IsFF1DOpenQ h 8) :
    ∀ L, IsFF1DOpenQ h L :=
  ho.elim (fun hp => noPred_cutoff_eight hp hk hf) (fun hs => noSucc_cutoff_eight hs hk hf)

lemma one_sided_four (ho : NoPred h ∨ NoSucc h)
    (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 4)
    (hf : IsFF1DOpenQ h 7) : ∀ L, IsFF1DOpenQ h L :=
  ho.elim (fun hp => noPred_four_cutoff_seven hp hk hg hf)
    (fun hs => noSucc_four_cutoff_seven hs hk hg hf)

lemma remaining_eight (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hf : IsFF1DOpenQ h 8) :
    Nonempty (BranchPair h) := by
  apply branch_pair_of_both hn
  · exact fun hp => hn (noPred_cutoff_eight hp hk hf)
  · exact fun hs => hn (noSucc_cutoff_eight hs hk hf)

lemma remaining_four (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 4)
    (hf : IsFF1DOpenQ h 7) : Nonempty (BranchPair h) := by
  apply branch_pair_of_both hn
  · exact fun hp => hn (noPred_four_cutoff_seven hp hk hg hf)
  · exact fun hs => hn (noSucc_four_cutoff_seven hs hk hg hf)

end
end QBranch

/-- The cutoff at eight outside simultaneous predecessor and successor
branching, with no positivity hypothesis. -/
theorem qutrit_rank_four_nonbranching_side_cutoff_eight (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 5)
    (ho : QBranch.NoPred h ∨ QBranch.NoSucc h) (hf : IsFF1DOpenQ h 8) :
    ∀ L, IsFF1DOpenQ h L :=
  QBranch.one_sided_cutoff ho hk hf

/-- The sharper bound for the four-dimensional cubic stratum
in the same orientations. -/
theorem qutrit_rank_four_nonbranching_side_four_cutoff_seven (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 5)
    (ho : QBranch.NoPred h ∨ QBranch.NoSucc h)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 4)
    (hf : IsFF1DOpenQ h 7) : ∀ L, IsFF1DOpenQ h L :=
  QBranch.one_sided_four ho hk hg hf

end PU2
