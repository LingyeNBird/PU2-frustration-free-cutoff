module

public import PU2.QutritRank4SliceQuotient

@[expose] public section


/-!
# The only possible late jump and its incoming edge

The exceptional dimension profile forces a unique source of branching
and a predecessor of that source. Running the quotient argument backwards
shows that every last-site contraction in length five has a kernel.
-/

namespace PU2
namespace QBranch
open scoped BigOperators Matrix
open Matrix QBoundary

noncomputable section

variable {h : TwoQuditOp 3}

lemma descent_rev (hd : DescentProfile h) : DescentProfile (revOp h) := by
  simpa only [DescentProfile,finrank_gs_revOp_b4] using hd

lemma profile_differences {z : V} (hd : DescentProfile h) (hz : D h 5 z = ⊥) :
    Module.finrank ℂ (W h 5 z) = 1 ∧ Module.finrank ℂ (W h 6 z) = 1 ∧
      ((Module.finrank ℂ (W h 7 z) = 2 ∧ Module.finrank ℂ (W h 8 z) = 1) ∨
       (Module.finrank ℂ (W h 7 z) = 1 ∧ Module.finrank ℂ (W h 8 z) = 2)) := by
  obtain ⟨_,h5,h6,h7,h8,h9⟩ := hd
  have he (j : ℕ) (hj : 5 ≤ j) := W_difference (n := j)
    (D_vanish_of_le h (m := 5) (by decide) (by omega) hz)
  have h56 := he 5 (by decide)
  have h67 := he 6 (by decide)
  have h78 := he 7 (by decide)
  have h89 := he 8 (by decide)
  simp only [Nat.reduceAdd] at h56 h67 h78 h89
  omega

lemma profile_succ (hd : DescentProfile h) (hz : dim h 5 = 0) :
    ∃ a : V, a ≠ 0 ∧ 2 ≤ Module.finrank ℂ (succ h a) := by
  obtain ⟨z,hz⟩ := (dim_zero_iff h 5).mp hz
  obtain ⟨h5,h6,⟨h7,_⟩|⟨h7,h8⟩⟩ := profile_differences hd hz
  · exact jump_plane (by decide) hz h5 h6 h7
  · exact jump_plane (n := 6) (by decide) (D_vanish_step h (by decide) hz) h6 h7 h8

lemma profile_reverse_positive (hp : NoPred h) (hd : DescentProfile h) :
    0 < dim (revOp h) 5 := by
  by_contra! he
  obtain ⟨a,ha,hb⟩ := profile_succ (descent_rev hd) (Nat.eq_zero_of_le_zero he)
  exact (by decide : ¬ 2 ≤ 1) (hb.trans ((noSucc_rev h).mpr hp a ha))

lemma profile_edge (hd : DescentProfile h) (hz : dim h 4 = 0) :
    ∃ x a : V, x ≠ 0 ∧ a ≠ 0 ∧ tensorVecQ x a ∈ opKerQ h ∧
      2 ≤ Module.finrank ℂ (succ h a) := by
  obtain ⟨z,hz⟩ := (dim_zero_iff h 4).mp hz
  have hz' : D h 5 z = ⊥ := D_vanish_step h (by decide) hz
  obtain ⟨h5,h6,⟨h7,_⟩|⟨h7,h8⟩⟩ := profile_differences hd hz'
  · have h4 : Module.finrank ℂ (W h 4 z) = 1 := by
      have he := W_difference (n := 4) hz'
      rw [hd.1,hd.2.1] at he
      omega
    exact jump_edge (by decide) hz h4 h5 h6 h7
  · exact jump_edge (by decide) hz' h5 h6 h7 h8

/-- A branching point with a predecessor. All data refer to the original
operator and the chosen orientation. -/
structure Fork (h : TwoQuditOp 3) where
  hk : Module.finrank ℂ (opKerQ h) = 5
  hn : ¬ ∀ L, IsFF1DOpenQ h L
  hp : NoPred h
  x : V
  a : V
  nx : x ≠ 0
  na : a ≠ 0
  xa : tensorVecQ x a ∈ opKerQ h
  branch : Module.finrank ℂ (succ h a) = 2

lemma fork_of_profile (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hd : DescentProfile h) (hz : dim h 4 = 0) :
    Nonempty (Fork h) := by
  obtain ⟨x,a,nx,na,xa,hy⟩ := profile_edge hd hz
  exact ⟨⟨hk,hn,hp,x,a,nx,na,xa,le_antisymm (succ_lt_top hn na) hy⟩⟩

theorem late_reduction (hp : NoPred h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hf : IsFF1DOpenQ h 8)
    (hz : dim h 4 = 0) :
    Nonempty (Fork h) ∧ DescentProfile h ∧ dim h 3 = 1 ∧ 0 < dim (revOp h) 5 := by
  obtain ⟨hd,h3⟩ := profile_eight hp hk hn hf hz
  exact ⟨fork_of_profile hp hk hn hd hz,hd,h3,profile_reverse_positive hp hd⟩

/-- If both branching planes are absent, a single vanishing fourth
boundary already proves the desired cutoff. -/
theorem cutoff_without_planes (hp : NoPred h) (hs : NoSucc h)
    (hk : Module.finrank ℂ (opKerQ h) = 5) (hz : dim h 4 = 0)
    (hf : IsFF1DOpenQ h 8) : ∀ L, IsFF1DOpenQ h L := by
  by_contra hn
  obtain ⟨⟨P⟩,_⟩ := late_reduction hp hk hn hf hz
  have he := hs P.a P.na
  rw [P.branch] at he
  omega

/-- Projective direction with its ambient submodule structure retained. -/
def ray (x : V) := Submodule.span ℂ {x}

lemma ray_mem (x : V) : x ∈ ray x := Submodule.subset_span (Set.mem_singleton x)

lemma ray_le_iff (x : V) (S : Submodule ℂ V) : ray x ≤ S ↔ x ∈ S :=
  Submodule.span_le.trans Set.singleton_subset_iff

lemma ray_scale {x : V} {c : ℂ} (hc : c ≠ 0) : ray (c • x) = ray x := by
  apply le_antisymm
  · exact (ray_le_iff _ _).mpr (Submodule.smul_mem _ _ (ray_mem _))
  · apply (ray_le_iff _ _).mpr
    exact Submodule.mem_span_singleton.mpr ⟨c⁻¹,inv_smul_smul₀ hc x⟩

lemma ray_of_mem {x y : V} (hy : y ≠ 0) (he : y ∈ ray x) : ray y = ray x := by
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp he
  exact ray_scale (fun hc => hy (by rw [hc,zero_smul]))

lemma scalar_of_ray {x y : V} (he : ray x = ray y) :
    ∃ c : ℂ, c • x = y :=
  Submodule.mem_span_singleton.mp (he.symm ▸ ray_mem y : y ∈ ray x)

lemma li_of_ne_ray {x y : V} (hx : x ≠ 0) (hy : y ≠ 0)
    (hne : ray x ≠ ray y) : LinearIndependent ℂ ![x,y] := by
  apply LinearIndependent.pair_iff.mpr
  intro a b he
  by_cases hb : b = 0
  · rw [hb,zero_smul,add_zero] at he
    exact ⟨(smul_eq_zero.mp he).resolve_right hx,hb⟩
  exfalso
  apply hne
  symm
  apply ray_of_mem hy
  apply ((ray x).smul_mem_iff hb).mp
  rw [eq_neg_of_add_eq_zero_right he]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (ray_mem x))

lemma ne_ray_of_li {x y : V} (hi : LinearIndependent ℂ ![x,y]) : ray x ≠ ray y := by
  intro he
  obtain ⟨_,hc⟩ := scalar_of_ray he
  exact pairLI_smul hi hc

lemma ray_pred {u v w : V} (hp : NoPred h) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (he : tensorVecQ u v ∈ opKerQ h) (hf : tensorVecQ w v ∈ opKerQ h) :
    ray u = ray w :=
  (ray_of_mem hw (Submodule.mem_span_singleton.mpr (pred_unique hp hu hv he hf))).symm

lemma ray_edge {u u' v v' : V} (he : tensorVecQ u v ∈ opKerQ h)
    (h₁ : ray u = ray u') (h₂ : ray v = ray v') : tensorVecQ u' v' ∈ opKerQ h := by
  obtain ⟨a,rfl⟩ := scalar_of_ray h₁
  obtain ⟨b,rfl⟩ := scalar_of_ray h₂
  rw [tensor_scale_left,tensor_scale_right]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ he)

lemma ray_transfer {x y : V} {S : Submodule ℂ V} (he : ray x = ray y) (hx : x ∈ S) :
    y ∈ S := (ray_le_iff _ _).mp (he ▸ (ray_le_iff _ _).mpr hx)

lemma edge_li {x y : V} (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hx : x ≠ 0) (hy : y ≠ 0) (he : tensorVecQ x y ∈ opKerQ h) :
    LinearIndependent ℂ ![x,y] := by
  apply li_of_ne_ray hx hy
  exact fun hr => no_loop hn hx (ray_edge he rfl hr.symm)

namespace Fork

def Y (P : Fork h) : Plane := ⟨succ h P.a,P.branch⟩

lemma edge_Y (P : Fork h) {v : V} : v ∈ P.Y.space ↔ tensorVecQ P.a v ∈ opKerQ h :=
  Iff.rfl

lemma a_out (P : Fork h) : P.a ∉ P.Y.space := no_loop P.hn P.na

lemma x_out (P : Fork h) : P.x ∉ P.Y.space :=
  no_two_cycle P.hn P.nx P.na P.xa

lemma ax_li (P : Fork h) : LinearIndependent ℂ ![P.a,P.x] :=
  pairLI_flip (edge_li P.hn P.nx P.na P.xa)

lemma only (P : Fork h) {u : V} (hu : u ≠ 0) (hne : ray u ≠ ray P.a) :
    Module.finrank ℂ (succ h u) ≤ 1 := by
  by_contra! ht
  have he := only_one_successor_branch P.hp P.na P.branch.ge ht
  exact hne (ray_of_mem hu (Submodule.mem_span_singleton.mpr he))

lemma succ_ray (P : Fork h) {u v w : V} (hu : u ≠ 0) (hne : ray u ≠ ray P.a)
    (hv : v ≠ 0) (hw : w ≠ 0)
    (he : tensorVecQ u v ∈ opKerQ h) (hf : tensorVecQ u w ∈ opKerQ h) :
    ray v = ray w := by
  have hr := eq_line_of_rank_le_one (P.only hu hne) hv ((mem_succ h u v).mpr he)
  exact (ray_of_mem hw (by unfold ray; rw [← hr]; exact (mem_succ h u w).mpr hf)).symm

lemma edge_out (P : Fork h) {u v : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (he : tensorVecQ u v ∈ opKerQ h) (hne : ray u ≠ ray P.a) : v ∉ P.Y.space :=
  fun hm => hne (ray_pred P.hp hu hv P.na he ((P.edge_Y).mp hm))

lemma distinct_source (P : Fork h) {u v : V} (he : tensorVecQ u v ∈ opKerQ h)
    (hv : v ∉ P.Y.space) : ray u ≠ ray P.a :=
  fun hr => hv (P.edge_Y.mpr (ray_edge he hr rfl))

lemma outside_edge (P : Fork h) {u v : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (he : tensorVecQ u v ∈ opKerQ h) :
    v ∉ P.Y.space ↔ ray u ≠ ray P.a :=
  ⟨P.distinct_source he,P.edge_out hu hv he⟩

/-- A selected equation for the successor plane. -/
def ell (P : Fork h) : V := Classical.choose P.Y.equation

lemma ell_ne (P : Fork h) : P.ell ≠ 0 := (Classical.choose_spec P.Y.equation).1

lemma ell_ker (P : Fork h) : P.Y.space = LinearMap.ker (ev P.ell) :=
  (Classical.choose_spec P.Y.equation).2

lemma ell_zero (P : Fork h) (v : V) : ev P.ell v = 0 ↔ v ∈ P.Y.space := by
  rw [P.ell_ker,LinearMap.mem_ker]

lemma ell_a (P : Fork h) : ev P.ell P.a ≠ 0 := mt (P.ell_zero _).mp P.a_out

lemma ell_x (P : Fork h) : ev P.ell P.x ≠ 0 := mt (P.ell_zero _).mp P.x_out

lemma first_full (P : Fork h) : (opKerQ h).map (firstEval P.ell) = ⊤ := by
  let S := (opKerQ h).map (firstEval P.ell)
  have hy : P.Y.space ≤ S := by
    intro y hy
    apply (S.smul_mem_iff P.ell_a).mp
    exact ⟨_,P.edge_Y.mp hy,firstEval_tensor _ _ _⟩
  have ha : P.a ∈ S := by
    apply (S.smul_mem_iff P.ell_x).mp
    exact ⟨_,P.xa,firstEval_tensor _ _ _⟩
  by_contra ht
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ht)
  rw [finrank_top, Module.finrank_fin_fun] at hlt
  have hle := Submodule.finrank_mono hy
  have he := Submodule.eq_of_le_of_finrank_eq hy
    (le_antisymm hle (by rw [P.Y.rank]; exact Nat.le_of_lt_succ hlt))
  exact P.a_out (he.symm ▸ ha)

lemma first_small (P : Fork h) :
    Module.finrank ℂ ↥(opKerQ h ⊓ LinearMap.ker (firstEval P.ell)) = 2 := by
  have he := Path.projection_rank (opKerQ h) (firstEval P.ell)
  rw [P.hk,P.first_full,finrank_top,Module.finrank_fin_fun] at he
  exact (show ∀ k : ℕ, 3 + k = 5 → k = 2 by omega) _ he

def image (P : Fork h) : Submodule ℂ V := (opKerQ h).map (lastEval P.ell)

lemma image_of_edge (P : Fork h) {u v : V} (he : tensorVecQ u v ∈ opKerQ h)
    (hv : v ∉ P.Y.space) : u ∈ P.image := by
  apply (P.image.smul_mem_iff (mt (P.ell_zero _).mp hv)).mp
  exact ⟨_,he,lastEval_tensor _ _ _⟩

lemma x_in (P : Fork h) : P.x ∈ P.image := P.image_of_edge P.xa P.a_out

lemma ell_in_image (P : Fork h) : ¬ P.image ≤ P.Y.space := fun he => P.x_out (he P.x_in)

lemma no_precursor_line (P : Fork h) (hr : Module.finrank ℂ P.image ≤ 1)
    {v : V} (hv : v ≠ 0) (hm : v ∈ P.image) {u : V} (hu : u ≠ 0) :
    tensorVecQ u v ∉ opKerQ h := by
  intro he
  have hs := eq_line_of_rank_le_one hr P.nx P.x_in
  have hvr : ray v = ray P.x := ray_of_mem hv (by unfold ray; rw [← hs]; exact hm)
  have hn : v ∉ P.Y.space := fun hy => P.x_out (ray_transfer hvr hy)
  have hur : ray u = ray P.x := ray_of_mem hu (by unfold ray; rw [← hs]; exact P.image_of_edge he hn)
  exact no_loop P.hn P.nx (ray_edge he hur hvr)

end Fork

def HasPred (h : TwoQuditOp 3) (v : V) : Prop :=
  ∃ u : V, u ≠ 0 ∧ tensorVecQ u v ∈ opKerQ h

def HasSucc (h : TwoQuditOp 3) (u : V) : Prop :=
  ∃ v : V, v ≠ 0 ∧ tensorVecQ u v ∈ opKerQ h

lemma hasPred_rev (h : TwoQuditOp 3) (v : V) :
    HasPred (revOp h) v ↔ HasSucc h v := by
  unfold HasPred HasSucc
  simp only [← mem_pred,pred_rev,mem_succ]

lemma hasSucc_rev (h : TwoQuditOp 3) (v : V) :
    HasSucc (revOp h) v ↔ HasPred h v := by
  unfold HasPred HasSucc
  simp only [← mem_succ,succ_rev,mem_pred]

lemma hasPred_of_ray {v w : V} (hr : ray v = ray w) (hp : HasPred h v) :
    HasPred h w := by
  obtain ⟨u,hu,he⟩ := hp
  exact ⟨u,hu,ray_edge he rfl hr⟩

lemma hasSucc_of_ray {u w : V} (hr : ray u = ray w) (hp : HasSucc h u) :
    HasSucc h w := by
  obtain ⟨v,hv,he⟩ := hp
  exact ⟨v,hv,ray_edge he hr rfl⟩

lemma not_all_target (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    ∃ v : V, v ≠ 0 ∧ ¬ HasPred h v := by
  by_contra! he
  apply not_all_rev hn
  apply ff_of_closed_vertices {v | v ≠ 0} ⟨![1,0,0],fun he => one_ne_zero (congrFun he 0)⟩
    (fun _ hv => hv)
  intro v hv
  exact (hasSucc_rev h v).mpr (he v hv)

end
end QBranch
end PU2
