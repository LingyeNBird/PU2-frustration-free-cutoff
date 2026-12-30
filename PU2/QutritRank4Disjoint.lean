module

public import PU2.QutritRank4DisjointLine

@[expose] public section


/-!
# Disjoint predecessor and successor planes at rank four

The two first-site images are Y and the plane B spanned by b and a
row v of the residual line. Their intersection is the line v. A word
starting on that line cannot continue beyond b. For the cubic count,
the two images contribute at most five dimensions in total.
-/

namespace PU2
namespace QBranch
open QBoundary QFront
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3}

namespace BranchPair
variable {P : BranchPair h}

lemma off_a_rank (P : BranchPair h) (hi : P.a ∉ P.X) {w : V} (hw : w ≠ 0)
    (hz : ev w P.a = 0) : 3 ≤ Module.finrank ℂ (inLeft h w) := by
  obtain ⟨t,ht,_,he,hli⟩ := P.transverse hi hw
  exact fork_rank_bound (Y := ⟨P.Y,P.out_dim⟩) hli P.hb
    (fun _ hy => ⟨hy,first_eval_zero hz⟩) ⟨ht,first_eval_zero he⟩

lemma off_a_image (P : BranchPair h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hi : P.a ∉ P.X) {w : V} (hw : w ≠ 0) (hz : ev w P.a = 0) :
    Module.finrank ℂ (QFront.image h w) ≤ 2 := by
  have hh := P.off_a_rank hi hw hz
  have hr := left_plus_image h w
  rw [hk] at hr
  exact (show ∀ a b : ℕ, 3 ≤ b → a+b = 5 → a ≤ 2 by omega) _ _ hh hr

lemma nonterminal_image (P : BranchPair h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hi : P.a ∉ P.X)
    (he : HasSucc h P.b) {z : V} (hz : z ≠ 0)
    (ha : ev z P.a = 0) (hb : ev z P.b = 0) :
    Module.finrank ℂ (QFront.image h z) ≤ 1 := by
  have hh := P.four_in_left hn hi hz ha hb he
  have hr := left_plus_image h z
  rw [hk] at hr
  exact (show ∀ a b : ℕ, 4 ≤ b → a+b = 5 → a ≤ 1 by omega) _ _ hh hr

namespace Residual.Test
variable {D : P.Residual}

lemma b_from_X (T : D.Test) : P.b ∈ (inLeft h D.α).map (firstEval T.w) := by
  obtain ⟨x,hx,hn⟩ := Set.not_subset.mp
    (show ¬ (P.X : Set V) ⊆ LinearMap.ker (ev T.w) from T.w_active)
  have hh : tensorVecQ x P.b ∈ inLeft h D.α :=
    ⟨hx,first_eval_zero ((D.X_zero _).mpr hx)⟩
  exact first_eval_image hh (fun he => hn (LinearMap.mem_ker.mpr he))

lemma v_from_X (T : D.Test) : T.v ∈ (inLeft h D.α).map (firstEval T.w) :=
  ⟨T.M,T.mem.1,rfl⟩

lemma from_X_rank (T : D.Test) :
    2 ≤ Module.finrank ℂ ((inLeft h D.α).map (firstEval T.w)) :=
  rank_of_pair T.bv_li T.b_from_X T.v_from_X

lemma B_le (T : D.Test) : T.B.space ≤ (inLeft h D.α).map (firstEval T.w) := by
  rw [T.B.spanned T.bv_li T.b_B T.v_B,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact T.b_from_X
  · exact T.v_from_X

lemma second_image (T : D.Test) : QFront.image h T.w = T.B.space := by
  have hs := T.B_le.trans (image_mono_left h D.α T.w)
  have hu := P.off_a_image D.hk D.hi T.nw T.wa
  exact (Submodule.eq_of_le_of_finrank_eq hs (le_antisymm (Submodule.finrank_mono hs)
    (hu.trans T.B.rank.ge))).symm

lemma left_line (T : D.Test) :
    Module.finrank ℂ ↥(inLeft h D.α ⊓ LinearMap.ker (firstEval T.w)) ≤ 1 := by
  have hr := Path.projection_rank (inLeft h D.α) (firstEval T.w)
  rw [D.left_three] at hr
  exact (show ∀ a b : ℕ, 2 ≤ a → a+b = 3 → b ≤ 1 by omega) _ _ T.from_X_rank hr

lemma left_rows (T : D.Test) {M : Pair} (hm : M ∈ inLeft h D.α)
    (hw : firstEval T.w M = 0) (i : Fin 3) : rowAt i M ∈ ray P.b := by
  obtain ⟨t,ht,htn,hzt,_⟩ := P.transverse D.hi T.nw
  have hl : tensorVecQ t P.b ∈ inLeft h D.α ⊓ LinearMap.ker (firstEval T.w) :=
    ⟨⟨ht,first_eval_zero ((D.X_zero _).mpr ht)⟩,first_eval_zero hzt⟩
  have he := Fork.generic_line T.left_line (tensor_ne_zero htn P.hb) hl
  have hM : M ∈ inLeft h D.α ⊓ LinearMap.ker (firstEval T.w) :=
    ⟨hm,LinearMap.mem_ker.mpr hw⟩
  rw [he] at hM
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hM
  rw [map_smul,row_tensor]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (ray_mem _))

lemma joint_zero (T : D.Test) (ht : ¬ HasSucc h P.b) : joint h 3 D.α T.w = ⊥ :=
  joint_terminal P.hb ht (fun _ hm hw => T.left_rows hm hw)

lemma common (T : D.Test) :
    QFront.image h D.α ⊓ QFront.image h T.w = ray T.v := by
  rw [D.small,T.second_image]
  have hne : P.Y ≠ T.B.space := fun hh => D.out_b (hh.symm ▸ T.b_B)
  exact plane_intersection_line (A := ⟨P.Y,P.out_dim⟩) (B := T.B) hne T.nv T.v_Y T.v_B

theorem vanish (T : D.Test) (ht : ¬ HasSucc h P.b) : dim h 4 = 0 :=
  fourth_of_joint T.nv T.v_succ P.hb ht (T.joint_zero ht) T.common.le

lemma cubic_le_sum (T : D.Test) (ht : ¬ HasSucc h P.b) :
    Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤
      Module.finrank ℂ (restrictFirst h 2 P.Y) +
      Module.finrank ℂ (restrictFirst h 2 T.B.space) := by
  have hh := cubic_cost h D.α T.w (T.joint_zero ht)
  rwa [D.small,T.second_image] at hh

lemma cubic_of_equal (T : D.Test) (ht : ¬ HasSucc h P.b) (heq : P.X = P.Y) :
    Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 5 := by
  have hx : P.X ≠ T.B.space :=
    fun he => P.b_outside D.hn (he.symm ▸ T.b_B)
  have hb := bound_off_both P D.hk D.hi (T.a_not_B heq) hx
  have hy : Module.finrank ℂ (restrictFirst h 2 P.Y) = 3 := by
    rw [← heq,D.kerX,restrict_dim_two,D.left_three]
  exact (T.cubic_le_sum ht).trans (Nat.add_le_add hy.le hb.le)

lemma cubic_of_different (T : D.Test) (ht : ¬ HasSucc h P.b) (heq : P.X ≠ P.Y) :
    Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 5 := by
  have hy := bound_off_both P D.hk D.hi (B := ⟨P.Y,P.out_dim⟩) (P.a_outside D.hn) heq
  have hb := bound_at_terminal (B := T.B) P.hb ht T.b_B
  exact (T.cubic_le_sum ht).trans (Nat.add_le_add hy.le hb)

theorem cubic_le_five (T : D.Test) (ht : ¬ HasSucc h P.b) :
    Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 5 := by
  by_cases he : P.X = P.Y
  · exact T.cubic_of_equal ht he
  · exact T.cubic_of_different ht he

end Residual.Test

theorem disjoint_terminal (P : BranchPair h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hi : P.a ∉ P.X) (ht : ¬ HasSucc h P.b) :
    dim h 4 = 0 ∧ Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 5 := by
  obtain ⟨α,hx,ha⟩ := equation_at _ P.in_dim hi
  obtain ⟨β,hy,hb⟩ := equation_at P.Y P.out_dim
    (show P.b ∉ P.Y from fun hh => hi (P.incident.mpr hh))
  rcases pair_image_or_full P (by rw [ha]; exact one_ne_zero : ev α P.a ≠ 0) with hsmall|hfull
  · let D : Residual P := ⟨hk,hn,hi,α,β,hx,hy,ha,hb,hsmall⟩
    obtain ⟨T⟩ := D.test_exists
    exact ⟨T.vanish ht,T.cubic_le_five ht⟩
  · exact first_full_bound P hk ht hx hfull

theorem disjoint_bounds (P : BranchPair h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hi : P.a ∉ P.X) :
    EitherZero h 4 ∧ Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 5 := by
  rcases P.terminal_either hk hn hi with ht|ht
  · obtain ⟨he,hh⟩ := P.disjoint_terminal hk hn hi ht
    exact ⟨Or.inl he,hh⟩
  · have hr : ¬ HasSucc (revOp h) P.reverse.b :=
      fun hs => ht ((hasSucc_rev h P.a).mp hs)
    obtain ⟨he,hh⟩ := P.reverse.disjoint_terminal (rev_rank h hk)
      (not_all_rev hn) (P.reverse_disjoint hi) hr
    rw [finrank_gs_revOp_b4] at hh
    exact ⟨Or.inr he,hh⟩

theorem disjoint_cutoff_eight (P : BranchPair h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hi : P.a ∉ P.X) (hf : IsFF1DOpenQ h 8) : ∀ L, IsFF1DOpenQ h L := by
  by_contra hn
  obtain ⟨he,hg⟩ := P.disjoint_bounds hk hn hi
  exact hn (five_of_either h hg he hf)

theorem disjoint_cutoff_seven (P : BranchPair h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hi : P.a ∉ P.X) (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 4)
    (hf : IsFF1DOpenQ h 7) : ∀ L, IsFF1DOpenQ h L := by
  by_contra hn
  exact hn (four_of_either h hg (P.disjoint_bounds hk hn hi).1 hf)

lemma incident_of_six (P : BranchPair h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hg : 6 ≤ Module.finrank ℂ (GroundSpace1DOpenQ h 3)) : P.a ∈ P.X := by
  by_contra hi
  exact (by decide : ¬ 6 ≤ 5) (hg.trans (P.disjoint_bounds hk hn hi).2)

lemma incident_of_eight (P : BranchPair h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hf : IsFF1DOpenQ h 8) : P.a ∈ P.X := by
  by_contra hi
  exact hn (P.disjoint_cutoff_eight hk hi hf)

lemma incident_of_seven (P : BranchPair h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 4)
    (hf : IsFF1DOpenQ h 7) : P.a ∈ P.X := by
  by_contra hi
  exact hn (P.disjoint_cutoff_seven hk hi hg hf)

end BranchPair

/-- Both branch points lie in the opposite planes, with an intermediate
point making the three into a basis. -/
structure Triangle (h : TwoQuditOp 3) where
  P : BranchPair h
  incident : P.a ∈ P.X
  t : V
  nt : t ≠ 0
  atE : tensorVecQ P.a t ∈ opKerQ h
  tbE : tensorVecQ t P.b ∈ opKerQ h

namespace Triangle

lemma make {P : BranchPair h} (hi : P.a ∈ P.X) : Nonempty (Triangle h) := by
  obtain ⟨t,ht,he,hf⟩ := P.middle
  exact ⟨⟨P,hi,t,ht,he,hf⟩⟩

def frame (T : Triangle h) (hn : ¬ ∀ L, IsFF1DOpenQ h L) : Frame :=
  ⟨T.P.a,T.t,T.P.b,T.P.independent hn T.incident T.nt T.atE T.tbE⟩

lemma abE (T : Triangle h) : tensorVecQ T.P.a T.P.b ∈ opKerQ h := T.incident

lemma t_X (T : Triangle h) : T.t ∈ T.P.X := T.tbE
lemma t_Y (T : Triangle h) : T.t ∈ T.P.Y := T.atE
lemma b_Y (T : Triangle h) : T.P.b ∈ T.P.Y := T.P.incident.mp T.incident

def reverse (T : Triangle h) : Triangle (revOp h) where
  P := T.P.reverse
  incident := T.P.reverse_incident T.incident
  t := T.t
  nt := T.nt
  atE := (edge_rev h _ _).mpr T.tbE
  tbE := (edge_rev h _ _).mpr T.atE

lemma X_span (T : Triangle h) (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    T.P.X = Submodule.span ℂ (Set.range ![T.P.a,T.t]) :=
  (Plane.mk _ T.P.in_dim).spanned (T.frame hn).ab T.incident T.t_X

lemma Y_span (T : Triangle h) (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    T.P.Y = Submodule.span ℂ (Set.range ![T.t,T.P.b]) :=
  (Plane.mk _ T.P.out_dim).spanned (T.frame hn).bc T.t_Y T.b_Y

lemma X_decomp (T : Triangle h) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    {v : V} (hv : v ∈ T.P.X) : ∃ c d : ℂ, v = c • T.P.a + d • T.t :=
  mix_of_mem (T.frame hn).ab T.P.in_dim T.incident T.t_X hv

lemma Y_decomp (T : Triangle h) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    {v : V} (hv : v ∈ T.P.Y) : ∃ c d : ℂ, v = c • T.t + d • T.P.b :=
  mix_of_mem (T.frame hn).bc T.P.out_dim T.t_Y T.b_Y hv

end Triangle

theorem eight_implies_triangle (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hf : IsFF1DOpenQ h 8) : Nonempty (Triangle h) := by
  obtain ⟨P⟩ := remaining_eight hk hn hf
  exact Triangle.make (P.incident_of_eight hk hn hf)

theorem seven_implies_triangle (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 4)
    (hf : IsFF1DOpenQ h 7) : Nonempty (Triangle h) := by
  obtain ⟨P⟩ := remaining_four hk hn hg hf
  exact Triangle.make (P.incident_of_seven hk hn hg hf)


namespace Triangle

lemma planes_distinct (T : Triangle h) (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    T.P.X ≠ T.P.Y := fun he => T.P.a_outside hn (he ▸ T.incident)

lemma common_line (T : Triangle h) (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    T.P.X ⊓ T.P.Y = ray T.t :=
  plane_intersection_line (A := ⟨_,T.P.in_dim⟩) (B := ⟨_,T.P.out_dim⟩)
    (T.planes_distinct hn) T.nt T.t_X T.t_Y

lemma no_t_return (T : Triangle h) (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    tensorVecQ T.t T.P.a ∉ opKerQ h :=
  no_two_cycle hn T.P.ha T.nt T.atE

lemma no_b_to_t (T : Triangle h) (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    tensorVecQ T.P.b T.t ∉ opKerQ h :=
  no_two_cycle hn T.nt T.P.hb T.tbE

lemma no_t_loop (T : Triangle h) (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    tensorVecQ T.t T.t ∉ opKerQ h := no_loop hn T.nt

lemma no_b_return (T : Triangle h) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    {u v : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (he : tensorVecQ T.P.b u ∈ opKerQ h) (hf : tensorVecQ u v ∈ opKerQ h) :
    v ∉ T.P.X := fun h => no_three_cycle hn T.P.hb hu hv he hf h

lemma no_a_return (T : Triangle h) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    {u v : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (he : tensorVecQ u T.P.a ∈ opKerQ h) (hf : tensorVecQ v u ∈ opKerQ h) :
    v ∉ T.P.Y := fun h => no_three_cycle hn hv hu T.P.ha hf he h

lemma reverse_X (T : Triangle h) : T.reverse.P.X = T.P.Y := T.P.reverse_X
lemma reverse_Y (T : Triangle h) : T.reverse.P.Y = T.P.X := T.P.reverse_Y

end Triangle

end
end QBranch
end PU2
