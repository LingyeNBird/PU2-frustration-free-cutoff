module

public import PU2.QutritRank3G9ProductCut

@[expose] public section


/-!
# A plane of possible exits

Suppose a source plane X contains a branching source a. Project the
pencil supported in X along a. Its image Z has dimension at most two.
Every edge from X off a ends in Z. Conversely each point of Z has
some predecessor in X, since the freedom at a cancels all but a
one-dimensional obstruction. In the exceptional case the point itself
is reached directly from a. In particular Z cannot equal X.

For an initial branch and terminal reverse branches the middle of the
two long paths forces the branch to lie on the source plane.
-/
namespace PU2.QR3.G9
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {a b u v w x y z t : V} {m n : ℕ}


lemma planes_agree {S T : Submodule ℂ V} (hs : Module.finrank ℂ S ≤ 2)
    (ht : Module.finrank ℂ T ≤ 2) (hi : LinearIndependent ℂ ![u,v])
    (hu : u ∈ S) (hv : v ∈ S) (hu' : u ∈ T) (hv' : v ∈ T) : S = T :=
  Plane.eq_of_points ⟨S,le_antisymm hs (rank_of_pair hi hu hv)⟩
    ⟨T,le_antisymm ht (rank_of_pair hi hu' hv')⟩ hi hu hv hu' hv'

/-- The support of the image away from a distinguished source. -/
structure ExitPlane (h : TwoQuditOp 3) (x a : V) (Z : Submodule ℂ V) : Prop where
  small : Module.finrank ℂ Z ≤ 2
  distinct : Z ≠ LinearMap.ker (ev x)
  forward : ∀ {u v : V}, u ≠ 0 → ev x u = 0 → ray u ≠ ray a →
    tensorVecQ u v ∈ opKerQ h → v ∈ Z
  back : ∀ {v : V}, v ∈ Z → ∃ u, u ≠ 0 ∧ ev x u = 0 ∧ tensorVecQ u v ∈ opKerQ h

lemma image_small (F : FinCase h) (hx : x ≠ 0) (ha : a ≠ 0)
    (hb : Branches h a) (hxa : ev x a = 0) (hta : ev t a = 0) :
    Module.finrank ℂ ((pencil h x).map (firstEval t)) ≤ 2 := by
  have hl : (succ h a).map (makeRight a) ≤ pencil h x ⊓ LinearMap.ker (firstEval t) := by
    rintro _ ⟨v,hv,rfl⟩
    rw [pencil_eq_first]
    change tensorVecQ a v ∈ _
    refine ⟨⟨hv,LinearMap.mem_ker.mpr ?_⟩,LinearMap.mem_ker.mpr ?_⟩
    · rw [firstEval_tensor,hxa,zero_smul]
    rw [firstEval_tensor,hta,zero_smul]
  have hd := (Submodule.equivMapOfInjective _ (makeRight_inj ha) (succ h a)).finrank_eq
  have hk := (hd ▸ hb : 2 ≤ Module.finrank ℂ ((succ h a).map (makeRight a)))
  have h₁ := hk.trans (Submodule.finrank_mono hl)
  have h₂ := rank_map_ker (pencil h x) (firstEval t)
  have h₃ := F.pair_upper hx
  rw [pencil_finrank] at h₃
  exact (show ∀ i j k : ℕ, 2 ≤ j → i + j = k → k ≤ 4 → i ≤ 2 by omega)
    _ _ _ h₁ h₂ h₃

lemma image_back (F : FinCase h) (hx : x ≠ 0) (hi : LinearIndependent ℂ ![a,w])
    (hb : Branches h a) (hxa : ev x a = 0) (hxw : ev x w = 0)
    (hta : ev t a = 0) (htw : ev t w = 1) (hv : v ∈ (pencil h x).map (firstEval t)) :
    ∃ u, u ≠ 0 ∧ ev x u = 0 ∧ tensorVecQ u v ∈ opKerQ h := by
  obtain ⟨M,hm,rfl⟩ := hv
  change M ∈ pencil h x at hm
  rw [pencil_eq_first,Submodule.mem_inf,LinearMap.mem_ker] at hm
  obtain ⟨d,hd⟩ := split_columns hx hi hxa hxw hta htw hm.2
  have ha := pairLI_left_ne hi
  obtain ⟨z,_,hz⟩ := (Plane.mk (succ h a)
    (le_antisymm (succ_lt_top F.finite ha) hb)).equation
  change succ h a = _ at hz
  by_cases hy : ev z (firstEval t M) = 0
  · refine ⟨a,ha,hxa,?_⟩
    rwa [← mem_succ,hz,LinearMap.mem_ker]
  let c := ev z d / ev z (firstEval t M)
  have he : tensorVecQ a (d - c • firstEval t M) ∈ opKerQ h := by
    rw [← mem_succ,hz,LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,
      show c = ev z d / ev z (firstEval t M) from rfl,div_mul_cancel₀ _ hy,sub_self]
  refine ⟨w + c • a,?_,?_,?_⟩
  · intro he'
    have hh := congrArg (ev t) he'
    rw [map_add,map_smul,hta,htw,smul_zero,add_zero,map_zero] at hh
    exact one_ne_zero hh
  · rw [map_add,map_smul,hxa,hxw,smul_zero,add_zero]
  have hk := hm.1
  rw [hd] at hk
  have hh := (opKerQ h).sub_mem hk he
  rw [tensor_sub_right,tensor_scale_right,sub_sub_eq_add_sub,
    add_assoc,add_comm (tensorVecQ a d),add_sub_cancel_right] at hh
  rw [tensor_add_left,tensor_scale_left]
  exact hh

lemma exitPlane (F : FinCase h) (hx : x ≠ 0) (ha : a ≠ 0) (hb : Branches h a)
    (hxa : ev x a = 0) : ∃ Z, ExitPlane h x a Z := by
  obtain ⟨w,hw,hi⟩ := second_of_two (plane_dim hx).ge ha
  have hxw := LinearMap.mem_ker.mp hw
  obtain ⟨t,htw,hta⟩ := dual_left (pairLI_flip hi)
  have ht : LinearIndependent ℂ ![x,t] := by
    apply li_of_not_smul hx
    intro c e
    have he := htw
    rw [← e,ev_comm,map_smul,ev_comm w,hxw,smul_zero] at he
    exact zero_ne_one he
  let Z := (pencil h x).map (firstEval t)
  have back : ∀ {v : V}, v ∈ Z → ∃ u, u ≠ 0 ∧ ev x u = 0 ∧ tensorVecQ u v ∈ opKerQ h :=
    fun hv => image_back F hx hi hb hxa hxw hta htw hv
  refine ⟨Z,image_small F hx ha hb hxa hta,?_,?_,back⟩
  · intro he
    let X : Plane := ⟨LinearMap.ker (ev x),plane_dim hx⟩
    have hc : Across (revOp h) X X := by
      intro v hv _
      obtain ⟨u,hu,hxu,hk⟩ := back (he.symm ▸ (show v ∈ LinearMap.ker (ev x) from hv))
      exact ⟨u,LinearMap.mem_ker.mpr hxu,hu,(edge_rev _ _ _).mpr hk⟩
    exact not_all_rev F.finite (across_cycle hc hc)
  intro u v hu hxu hne hk
  have htu : ev t u ≠ 0 := fun he =>
    hne (ray_of_mem hu (two_cuts_line ha hxa hta ht hxu he))
  apply (Z.smul_mem_iff htu).mp
  refine ⟨tensorVecQ u v,?_,firstEval_tensor _ _ _⟩
  rw [pencil_eq_first]
  exact ⟨hk,LinearMap.mem_ker.mpr (by rw [firstEval_tensor,hxu,zero_smul])⟩

lemma full_plane (P : Factor h x y) (ha : a ≠ 0) (hb : Branches h a)
    (hxa : ev x a ≠ 0) : succ h a = LinearMap.ker (ev y) := by
  apply Submodule.eq_of_le_of_finrank_eq _
    ((le_antisymm (succ_lt_top P.finite.finite ha) hb).trans (plane_dim P.right).symm)
  intro v hv
  exact LinearMap.mem_ker.mpr ((P.edge hv).resolve_left hxa)

/-- A point of Y reached after two steps and having a successor forces
every initial branch onto X. -/
lemma on_plane (P : Factor h x y) (K : Initial (revOp h)) (ha : a ≠ 0) (hb : Branches h a)
    (hp : ¬ HasPred h a) (hw : w ≠ 0) (hy : ev y w = 0) (hs : HasSucc h w)
    (he : Starts (revOp h) 2 w) : ev x a = 0 := by
  by_contra hxa
  obtain ⟨u,hu,hu',he⟩ := starts_next he
  have hm : a ∈ pred h w := by
    rw [mem_pred,← mem_succ,full_plane P ha hb hxa,LinearMap.mem_ker]
    exact hy
  rw [K.incoming hw hs hu ((edge_rev _ _ _).mp he)] at hm
  exact hp (hasPred_of_ray (ray_of_mem ha hm).symm ((hasSucc_rev _ _).mp (starts_source hu')))

/-- A projection that works for every source in X with a predecessor. -/
structure InitialExit (h : TwoQuditOp 3) (x : V) (Z : Submodule ℂ V) : Prop where
  small : Module.finrank ℂ Z ≤ 2
  distinct : Z ≠ LinearMap.ker (ev x)
  forward : ∀ {u v : V}, u ≠ 0 → ev x u = 0 → HasPred h u →
    tensorVecQ u v ∈ opKerQ h → v ∈ Z
  back : ∀ {v : V}, v ∈ Z → ∃ u, u ≠ 0 ∧ ev x u = 0 ∧ tensorVecQ u v ∈ opKerQ h

lemma initial_exit (P : Factor h x y) (H : Initial h) (K : Initial (revOp h))
    (hs : ¬NoSucc h) (hw : w ≠ 0) (hy : ev y w = 0) (hsw : Starts h 4 w)
    (he : Starts (revOp h) 4 w) : ∃ Z, InitialExit h x Z := by
  obtain ⟨a,ha,hb⟩ := branch_exists hs
  have hp := H a ha hb
  have hxa := on_plane P K ha hb hp hw hy (starts_source hsw) (starts_mono (by decide) he)
  obtain ⟨Z,hz⟩ := exitPlane P.finite P.left ha hb hxa
  exact ⟨Z,hz.small,hz.distinct,fun hu hxu hpr => hz.forward hu hxu
    (fun hr => hp (hasPred_of_ray hr hpr)),hz.back⟩

end
end PU2.QR3.G9
