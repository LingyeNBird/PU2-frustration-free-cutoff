module

public import PU2.QutritRank4LateBranch

@[expose] public section


/-!
# Finiteness arguments on directions

Only finitely many directions can occur in a two-dimensional space
of products if neither factor is repeated. The elementary cover and
avoidance lemmas here let us use this observation also on a restricted
set of sources or targets.
-/

namespace PU2
namespace QBranch
open scoped BigOperators Matrix
open Matrix QBoundary

noncomputable section

variable {h : TwoQuditOp 3}

/-- A finite cover by one-dimensional vector subspaces. -/
def Few (A : V → Prop) : Prop :=
  ∃ S : Set (Submodule ℂ V), S.Finite ∧ ∀ x : V, x ≠ 0 → A x → ray x ∈ S

namespace Few
variable {A B : V → Prop}

lemma mono (hf : Few A) (hi : ∀ x, x ≠ 0 → B x → A x) : Few B := by
  obtain ⟨s,hs,he⟩ := hf
  exact ⟨s,hs,fun x hx hu => he x hx (hi x hx hu)⟩

lemma union (h₁ : Few A) (h₂ : Few B) : Few fun v => A v ∨ B v := by
  obtain ⟨s,hs,hs'⟩ := h₁
  obtain ⟨t,ht,ht'⟩ := h₂
  exact ⟨s ∪ t,hs.union ht,fun x hx h => h.imp (hs' x hx) (ht' x hx)⟩

lemma point (x : V) : Few fun v => ray v = ray x :=
  ⟨{ray x},Set.finite_singleton _,fun _ _ he => he⟩

lemma outside (ha : ¬ Few A) (hb : Few B) : ∃ x : V, x ≠ 0 ∧ A x ∧ ¬ B x := by
  by_contra! h
  exact ha (hb.mono h)

lemma exists_one (ha : ¬ Few A) : ∃ x : V, x ≠ 0 ∧ A x := by
  by_contra! h
  exact ha ⟨∅,Set.finite_empty,fun x hx he => (h x hx he).elim⟩

lemma exists_two (ha : ¬ Few A) :
    ∃ x y : V, x ≠ 0 ∧ A x ∧ y ≠ 0 ∧ A y ∧ LinearIndependent ℂ ![x,y] := by
  obtain ⟨x,hx,h₁⟩ := exists_one ha
  obtain ⟨y,hy,h₂,hne⟩ := outside ha (point x)
  exact ⟨x,y,hx,h₁,hy,h₂,li_of_ne_ray hx hy (Ne.symm hne)⟩

lemma exists_three (ha : ¬ Few A) :
    ∃ x y z : V, x ≠ 0 ∧ A x ∧ y ≠ 0 ∧ A y ∧ z ≠ 0 ∧ A z ∧
      LinearIndependent ℂ ![x,y] ∧ LinearIndependent ℂ ![x,z] ∧
      LinearIndependent ℂ ![y,z] := by
  obtain ⟨x,y,hx,h₁,hy,h₂,hxy⟩ := exists_two ha
  obtain ⟨z,hz,h₃,hne⟩ := outside ha ((point x).union (point y))
  exact ⟨x,y,z,hx,h₁,hy,h₂,hz,h₃,hxy,li_of_ne_ray hx hz
    (fun he => hne (Or.inl he.symm)),li_of_ne_ray hy hz (fun he => hne (Or.inr he.symm))⟩

/-- A relation with at most one output direction over each input
direction carries a finite family to a finite family. -/
lemma transfer (ha : Few A) (R : V → V → Prop)
    (hcov : ∀ y, y ≠ 0 → B y → ∃ x, x ≠ 0 ∧ A x ∧ R x y)
    (hu : ∀ x x' y y', x ≠ 0 → x' ≠ 0 → y ≠ 0 → y' ≠ 0 →
      A x → A x' → R x y → R x' y' → ray x = ray x' → ray y = ray y') : Few B := by
  classical
  obtain ⟨S,hS,hm⟩ := ha
  let T := fun L : Submodule ℂ V =>
    {M : Submodule ℂ V | ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ A x ∧ R x y ∧ ray x = L ∧ ray y = M}
  have ht (L : Submodule ℂ V) : (T L).Finite := by
    apply Set.Subsingleton.finite
    rintro _ ⟨x,y,hx,hy,ha,hr,hL,rfl⟩ _ ⟨x',y',hx',hy',ha',hr',hL',rfl⟩
    exact hu x x' y y' hx hx' hy hy' ha ha' hr hr' (hL.trans hL'.symm)
  refine ⟨⋃ L ∈ S, T L,hS.biUnion (fun L _ => ht L),?_⟩
  intro y hy hB
  obtain ⟨x,hx,ha,hr⟩ := hcov y hy hB
  exact Set.mem_biUnion (hm x hx ha) ⟨x,y,hx,hy,ha,hr,rfl,rfl⟩

lemma from_targets (hp : NoPred h) (ha : Few A) :
    Few fun u => ∃ v, v ≠ 0 ∧ A v ∧ tensorVecQ u v ∈ opKerQ h := by
  apply ha.transfer (fun v u => tensorVecQ u v ∈ opKerQ h) (fun _ _ h => h)
  intro v v' u u' hv _ hu hu' _ _ he he' hrr
  exact ray_pred hp hu hv hu' he (ray_edge he' rfl hrr.symm)

lemma from_sources (ha : Few A)
    (hu : ∀ u, u ≠ 0 → A u → Module.finrank ℂ (succ h u) ≤ 1) :
    Few fun v => ∃ u, u ≠ 0 ∧ A u ∧ tensorVecQ u v ∈ opKerQ h := by
  apply ha.transfer (fun u v => tensorVecQ u v ∈ opKerQ h) (fun _ _ h => h)
  intro u u' v v' h₁ _ hv hv' ha _ he he' hr
  have hs : succ h u = ray v :=
    eq_line_of_rank_le_one (hu _ h₁ ha) hv ((mem_succ h _ _).mpr he)
  exact (ray_of_mem hv' (hs ▸ (mem_succ h _ _).mpr (ray_edge he' hr.symm rfl))).symm

lemma in_line {S : Submodule ℂ V} (hs : Module.finrank ℂ S ≤ 1) :
    Few fun v => v ∈ S := by
  by_contra he
  obtain ⟨_,_,_,hm,_,hn,hli⟩ := exists_two he
  exact (by decide : ¬ 2 ≤ 1) ((rank_of_pair hli hm hn).trans hs)

lemma affine_inj {x y : V} (hli : LinearIndependent ℂ ![x,y]) :
    Function.Injective (fun c : ℂ => ray (x + c • y)) := by
  intro c d he
  obtain ⟨k,hk⟩ := scalar_of_ray he
  have hu : (k-1) • x + (k*c-d) • y = 0 := by
    rw [sub_smul,one_smul,sub_smul,← smul_smul]
    rw [smul_add] at hk
    exact (show k • x - x + (k • c • y - d • y) =
      (k • x + k • c • y) - (x + d • y) by abel).trans (sub_eq_zero.mpr hk)
  obtain ⟨h₁,h₂⟩ := LinearIndependent.pair_iff.mp hli _ _ hu
  rw [sub_eq_zero.mp h₁,one_mul,sub_eq_zero] at h₂
  exact h₂

lemma affine_ne {x y : V} (hli : LinearIndependent ℂ ![x,y]) (c : ℂ) :
    x + c • y ≠ 0 := by
  intro he
  have hz : (1 : ℂ) • x + c • y = 0 := by rwa [one_smul]
  exact one_ne_zero (LinearIndependent.pair_iff.mp hli _ _ hz).1

lemma avoid_pair (ha : Few A) {x y : V} (hli : LinearIndependent ℂ ![x,y]) :
    ∃ c : ℂ, ¬ A (x + c • y) := by
  obtain ⟨S,hS,hm⟩ := ha
  obtain ⟨c,hc⟩ := (hS.preimage (affine_inj hli).injOn).exists_notMem
  exact ⟨c,fun he => hc (hm _ (affine_ne hli c) he)⟩

lemma avoid (ha : Few A) {S : Submodule ℂ V} (hs : 2 ≤ Module.finrank ℂ S) :
    ∃ x ∈ S, x ≠ 0 ∧ ¬ A x := by
  have hs' : S ≠ ⊥ := by intro he; rw [he,finrank_bot] at hs; omega
  obtain ⟨x,hx,hxn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs'
  have hy : ¬ S ≤ ray x := by
    intro hle
    have hh := hs.trans (Submodule.finrank_mono hle)
    rw [ray,finrank_span_singleton hxn] at hh
    omega
  obtain ⟨y,hy,hyx⟩ := Set.not_subset.mp (show ¬ (S : Set V) ⊆ ray x from hy)
  have hyn : y ≠ 0 := by intro he; exact hyx (he.symm ▸ Submodule.zero_mem _)
  have hi := li_of_ne_ray hxn hyn (fun he => hyx (he.symm ▸ ray_mem y))
  obtain ⟨c,hc⟩ := ha.avoid_pair hi
  exact ⟨_,S.add_mem hx (S.smul_mem c hy), affine_ne hi c,hc⟩

end Few

namespace Plane

def through {u v : V} (hli : LinearIndependent ℂ ![u,v]) : Plane :=
  ⟨Submodule.span ℂ (Set.range ![u,v]),by rw [finrank_span_eq_card hli,Fintype.card_fin]⟩

lemma through_left {u v : V} (hli : LinearIndependent ℂ ![u,v]) :
    u ∈ (through hli).space := Submodule.subset_span ⟨0,rfl⟩

lemma through_right {u v : V} (hli : LinearIndependent ℂ ![u,v]) :
    v ∈ (through hli).space := Submodule.subset_span ⟨1,rfl⟩

lemma not_few (P : Plane) : ¬ Few fun v => v ∈ P.space := by
  intro hf
  obtain ⟨_,hm,_,hn⟩ := hf.avoid P.rank.ge
  exact hn hm

lemma few_inter (P Q : Plane) (hne : P.space ≠ Q.space) :
    Few fun v => v ∈ P.space ∧ v ∈ Q.space := by
  by_contra hmany
  obtain ⟨_,_,_,⟨hp,hq⟩,_,⟨hp',hq'⟩,hli⟩ := Few.exists_two hmany
  exact hne (P.eq_of_points Q hli hp hp' hq hq')

lemma outside_not_few (P : Plane) : ¬ Few fun v => v ∉ P.space := by
  intro hf
  obtain ⟨z,hz,he⟩ := P.equation
  obtain ⟨x,hx⟩ := ev_surjective hz 1
  obtain ⟨y,hy,hyn⟩ := P.exists_point
  have hxn : x ≠ 0 := by intro ex; simp [ex] at hx
  have hx' : x ∉ P.space := by rw [he,LinearMap.mem_ker,hx]; exact one_ne_zero
  have hli := li_of_ne_ray hxn hyn (fun e => hx' (ray_transfer e.symm hy))
  obtain ⟨c,hc⟩ := hf.avoid_pair hli
  have hm := Classical.byContradiction hc
  exact hx' (by simpa using P.space.sub_mem hm (P.space.smul_mem c hy))

end Plane

/-- Distinct sources in the absence of predecessor planes have distinct
targets, without any assumption of uniqueness in the other direction. -/
lemma target_li {x y u v : V} (hp : NoPred h) (hx : x ≠ 0) (hy : y ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hli : LinearIndependent ℂ ![x,y])
    (he : tensorVecQ x u ∈ opKerQ h) (hf : tensorVecQ y v ∈ opKerQ h) :
    LinearIndependent ℂ ![u,v] := by
  apply li_of_ne_ray hu hv
  intro hr
  exact ne_ray_of_li hli (ray_pred hp hx hu hy he (ray_edge hf rfl hr.symm))

/-- Two dimensions of pair space cannot support infinitely many distinct
sources, since three separated products are independent. -/
lemma few_on_pairs (hp : NoPred h) {T : Submodule ℂ Pair} (ht : Module.finrank ℂ T ≤ 2) :
    Few fun x => ∃ u, u ≠ 0 ∧ tensorVecQ x u ∈ opKerQ h ∧ tensorVecQ x u ∈ T := by
  by_contra hn
  obtain ⟨_,_,_,hx,⟨_,hu,he,ht₁⟩,hy,⟨_,hv,hf,ht₂⟩,_,⟨_,hw,_,ht₃⟩,hxy,hxz,hyz⟩ :=
    Few.exists_three hn
  have hl := triple_products hxz hyz (target_li hp hx hy hu hv hxy he hf) hw
  exact (by decide : ¬ 3 ≤ 2) ((rank_of_triple hl ht₁ ht₂ ht₃).trans ht)

lemma few_in_plane (hp : NoPred h) (hn : ¬ ∀ L, IsFF1DOpenQ h L) (P : Plane) :
    Few fun u => u ∈ P.space ∧ ∃ v, v ≠ 0 ∧ v ∈ P.space ∧ tensorVecQ u v ∈ opKerQ h := by
  apply (few_on_pairs hp (binary_kernel_bound hn P.space P.rank)).mono
  rintro _ _ ⟨hu,v,hv,hm,he⟩
  exact ⟨v,hv,he,he,tensor_mem hu hm⟩

lemma few_out_of_plane (hp : NoPred h) (P : Plane) {T : Pair →ₗ[ℂ] V}
    (ht : Module.finrank ℂ ((opKerQ h).map T) ≤ 1)
    (he : ∀ u v : V, u ∉ P.space → tensorVecQ u v ∈ opKerQ h → v ∈ (opKerQ h).map T) :
    Few fun u => u ∉ P.space ∧ HasSucc h u := by
  apply (Few.from_targets hp (Few.in_line ht)).mono
  rintro x _ ⟨hx,v,hv,he'⟩
  exact ⟨v,hv,he x v hx he',he'⟩

namespace Fork

lemma few_on_Y (P : Fork h) : Few fun u => u ∈ P.Y.space ∧ HasSucc h u := by
  apply (few_on_pairs P.hp P.first_small.le).mono
  rintro u _ ⟨hu,v,hv,he⟩
  refine ⟨v,hv,he,he,LinearMap.mem_ker.mpr ?_⟩
  rw [firstEval_tensor,(P.ell_zero u).mpr hu,zero_smul]

lemma image_has_gap (P : Fork h) : ∃ v ∈ P.image, v ≠ 0 ∧ ¬ HasPred h v := by
  have hr := Submodule.finrank_le P.image
  rw [Module.finrank_fin_fun] at hr
  by_cases hsmall : Module.finrank ℂ P.image ≤ 1
  · refine ⟨P.x,P.x_in,P.nx,?_⟩
    rintro ⟨u,hu,he⟩
    exact P.no_precursor_line hsmall P.nx P.x_in hu he
  by_cases htop : Module.finrank ℂ P.image = 3
  · have he := Submodule.eq_top_of_finrank_eq (show Module.finrank ℂ P.image =
        Module.finrank ℂ V from htop.trans (Module.finrank_fin_fun ℂ).symm)
    obtain ⟨v,hv,hn⟩ := not_all_target P.hn
    exact ⟨v,he.symm ▸ Submodule.mem_top,hv,hn⟩
  let S : Plane := ⟨P.image,by omega⟩
  have hne : S.space ≠ P.Y.space := fun he => P.ell_in_image he.le
  have hc := S.few_inter P.Y hne
  have hf : Few fun v => v ∈ S.space ∧ HasPred h v := by
    have hi := few_in_plane P.hp P.hn S
    have he : Few fun u => (u ∈ S.space ∧
        ∃ v, v ≠ 0 ∧ v ∈ S.space ∧ tensorVecQ u v ∈ opKerQ h) ∧ ray u ≠ ray P.a :=
      hi.mono (fun _ _ h => h.1)
    have hh := he.from_sources (h := h) (fun u hu he => P.only hu he.2)
    apply (hc.union hh).mono
    rintro v hv ⟨hm,u,hn,hed⟩
    by_cases hg : v ∈ P.Y.space
    · exact Or.inl ⟨hm,hg⟩
    exact Or.inr ⟨u,hn,⟨⟨P.image_of_edge hed hg,v,hv,hm,hed⟩,
      P.distinct_source hed hg⟩,hed⟩
  obtain ⟨v,hv,hvn,hno⟩ := hf.avoid S.rank.ge
  exact ⟨v,hv,hvn,fun hp => hno ⟨hv,hp⟩⟩


/-- If there are only finitely many sources outside one plane,
only finitely many vertices occur in the middle of a two-edge path. -/
lemma few_middle_of_outside (P : Fork h) (X : Plane)
    (hs : Few fun u => u ∉ X.space ∧ HasSucc h u) :
    Few fun u => HasPred h u ∧ HasSucc h u := by
  let A := fun w => ray w ≠ ray P.a ∧ ((w ∉ X.space ∧ HasSucc h w) ∨
    (w ∈ X.space ∧ ∃ v, v ≠ 0 ∧ v ∈ X.space ∧ tensorVecQ w v ∈ opKerQ h))
  have ha : Few A := (hs.union (few_in_plane P.hp P.hn X)).mono (fun _ _ he => he.2)
  have hf := ha.from_sources (h := h) (fun u hu he => P.only hu he.1)
  apply (hs.union (P.few_on_Y.union hf)).mono
  rintro v hv ⟨⟨w,hw,he⟩,hsu⟩
  by_cases h₁ : v ∈ X.space
  · right
    by_cases h₂ : v ∈ P.Y.space
    · exact Or.inl ⟨h₂,hsu⟩
    right
    refine ⟨w,hw,⟨P.distinct_source he h₂,?_⟩,he⟩
    by_cases h₃ : w ∈ X.space
    · exact Or.inr ⟨h₃,v,hv,h₁,he⟩
    · exact Or.inl ⟨h₃,v,hv,he⟩
  · exact Or.inl ⟨h₁,hsu⟩

lemma few_middle_of_rank (P : Fork h) (X : Plane) (z : V)
    (hz : X.space = LinearMap.ker (ev z))
    (hr : Module.finrank ℂ ((opKerQ h).map (firstEval z)) ≤ 1) :
    Few fun u => HasPred h u ∧ HasSucc h u := by
  apply P.few_middle_of_outside X
  apply few_out_of_plane P.hp X hr
  intro u v hu he
  rw [hz,LinearMap.mem_ker] at hu
  apply (Submodule.smul_mem_iff _ hu).mp
  exact ⟨_,he,firstEval_tensor _ _ _⟩

lemma few_middle_of_targets (P : Fork h) (J : Plane)
    (hj : ∀ v, v ≠ 0 → HasPred h v → v ∉ P.Y.space → v ∈ J.space) :
    Few fun u => HasPred h u ∧ HasSucc h u := by
  apply (P.few_on_Y.union ((Few.point P.a).union (few_in_plane P.hp P.hn J))).mono
  rintro u hu ⟨hp,⟨v,hv,he⟩⟩
  by_cases ha : ray u = ray P.a
  · exact Or.inr (Or.inl ha)
  by_cases hy : u ∈ P.Y.space
  · exact Or.inl ⟨hy,v,hv,he⟩
  exact Or.inr (Or.inr ⟨hj _ hu hp hy,v,hv,hj _ hv ⟨u,hu,he⟩ (P.edge_out hu hv he ha),he⟩)

end Fork
end
end QBranch
end PU2
