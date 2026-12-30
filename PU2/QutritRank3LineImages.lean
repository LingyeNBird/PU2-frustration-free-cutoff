module

public import PU2.QutritRank3ProductPaths
public import PU2.QutritRank3SquareTable

@[expose] public section


/-!
# Images of source lines and exits from an infinite set

In the absence of product relations every first-plane restriction of
the physical kernel has dimension three. Given a plane of sources,
project away from an extra source direction on the same plane. This
costs one dimension and retains any three preassigned targets. Hence
all targets lie on one projective line.

A second elementary lemma uses only unique predecessors. Every infinite
set of sources in a finite system has infinitely many directions with
an edge out of the set.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

variable {a b c : V}

def NoProducts (h : TwoQuditOp 3) : Prop :=
  ∀ a b : V, a ≠ 0 → b ≠ 0 → tensorVecQ a b ∉ rowSpaceQ h

lemma FinCase.no_products (F : FinCase h) (he : ¬ ∃ a b, Factor h a b) : NoProducts h :=
  fun a b ha hb hr => he ⟨a,b,F,ha,hb,hr⟩

lemma NoProducts.reverse (H : NoProducts h) : NoProducts (revOp h) := by
  intro a b ha hb hr
  rw [flip_relation,flip_tensor] at hr
  exact H b a hb ha hr

lemma NoProducts.empty (H : NoProducts h) (z : V) : EmptyPencil (koszulDualOp h) z := by
  intro a b ha hb ht
  have hh := ((pencil_iff _ _ _).mp ht).1
  rw [opKerQ_koszulDualOp] at hh
  exact H a b ha hb hh

theorem NoProducts.pencil_rank (H : NoProducts h) (F : FinCase h) (hz : z ≠ 0) :
    Module.finrank ℂ (pencil h z) = 3 := by
  rw [← pencil_finrank]
  apply F.pair_exact
  rintro ⟨v,hv,he⟩
  rw [opKerQ_koszulDualOp] at he
  exact H z v hz hv he

/-- Every nonzero source in the first plane has at least one
successor and every successor belongs to the second plane. -/
structure Sends (h : TwoQuditOp 3) (z w : V) : Prop where
  nz : z ≠ 0
  nw : w ≠ 0
  sources : SourcesOn h z
  send : ∀ x y, x ≠ 0 → ev z x = 0 → tensorVecQ x y ∈ opKerQ h → ev w y = 0

lemma Sends.distinct (H : Sends h z w) (F : FinCase h) : ray z ≠ ray w := by
  intro he
  obtain ⟨v,hv,hn⟩ := (Plane.mk _ (plane_dim H.nz)).exists_point
  apply F.finite
  apply ff_of_closed_vertices {x | x ≠ 0 ∧ ev z x = 0}
    ⟨v,hn,LinearMap.mem_ker.mp hv⟩ (fun _ hx => hx.1)
  rintro x ⟨hx,hz⟩
  obtain ⟨y,hy,hxy⟩ := H.sources _ hz
  obtain ⟨c,hc⟩ := scalar_of_ray he.symm
  have hh := H.send _ _ hx hz hxy
  exact ⟨y,⟨hy,by rw [← hc,ev_comm,map_smul,ev_comm y w,hh,smul_zero]⟩,hxy⟩

lemma Sends.no_cycle (H : Sends h z w) (K : Sends h w t) (F : FinCase h) :
    ray t ≠ ray z := by
  intro he
  obtain ⟨v,hv,hn⟩ := (Plane.mk _ (plane_dim H.nz)).exists_point
  apply F.finite
  apply ff_of_closed_vertices {x | x ≠ 0 ∧ (ev z x = 0 ∨ ev w x = 0)}
    ⟨v,hn,Or.inl (LinearMap.mem_ker.mp hv)⟩ (fun _ hx => hx.1)
  rintro x ⟨hx,hz|hw⟩
  · obtain ⟨y,hy,hxy⟩ := H.sources _ hz
    exact ⟨y,⟨hy,Or.inr (H.send _ _ hx hz hxy)⟩,hxy⟩
  · obtain ⟨y,hy,hxy⟩ := K.sources _ hw
    obtain ⟨c,hc⟩ := scalar_of_ray he
    have hh := K.send _ _ hx hw hxy
    exact ⟨y,⟨hy,Or.inl (by rw [← hc,ev_comm,map_smul,ev_comm y t,hh,smul_zero])⟩,hxy⟩

lemma ray_ev_zero (he : ray z = ray w) (hv : ev z v = 0) : ev w v = 0 := by
  obtain ⟨r,rfl⟩ := scalar_of_ray he
  rw [ev_comm,map_smul,ev_comm v z,hv,smul_zero]

lemma Sends.change (H : Sends h z w) (hz : ray z = ray x) (hw : ray w = ray y)
    (hx : x ≠ 0) (hy : y ≠ 0) : Sends h x y :=
  ⟨hx,hy,fun _ he => H.sources _ (ray_ev_zero hz.symm he),
    fun _ _ hn he hf => ray_ev_zero hw (H.send _ _ hn (ray_ev_zero hz.symm he) hf)⟩

lemma outside_cut (_hz : z ≠ 0) (ha : a ≠ 0) (ha' : ev z a = 0)
    (hb : ev z b = 0) (hba : ray b ≠ ray a) (hb' : b ≠ 0)
    (hw : ev w a = 0) (hi : LinearIndependent ℂ ![z,w]) : ev w b ≠ 0 := by
  intro he
  exact hba (ray_of_mem hb' (two_cuts_line ha ha' hw hi hb he))

lemma NoProducts.drop (H : NoProducts h) (F : FinCase h) (hz : z ≠ 0)
    (ha : a ≠ 0) (ha' : ev z a = 0) (hs : HasSucc h a) (hw : ev w a = 0) :
    Module.finrank ℂ ((pencil h z).map (firstEval w)) ≤ 2 := by
  obtain ⟨u,hu,he⟩ := hs
  have hh : pencil h z ⊓ LinearMap.ker (firstEval w) ≠ ⊥ := by
    intro h₀
    have hm : tensorVecQ a u ∈ pencil h z ⊓ LinearMap.ker (firstEval w) :=
      ⟨(mem_pencil_product _ _ _ _ hu).mpr ⟨he,ha'⟩,
        LinearMap.mem_ker.mpr (by rw [firstEval_tensor,hw,zero_smul])⟩
    rw [h₀,Submodule.mem_bot] at hm
    exact tensor_ne_zero ha hu hm
  have hr := rank_map_ker (pencil h z) (firstEval w)
  rw [H.pencil_rank F hz] at hr
  have hl := Submodule.one_le_finrank_iff.mpr hh
  omega

def Receives (h : TwoQuditOp 3) (z u : V) : Prop :=
  ∃ x, x ≠ 0 ∧ ev z x = 0 ∧ tensorVecQ x u ∈ opKerQ h

lemma projected_target (hx : ev z x = 0) (he : tensorVecQ x u ∈ opKerQ h)
    (hw : ev w x ≠ 0) : u ∈ (pencil h z).map (firstEval w) := by
  by_cases hu : u = 0
  · rw [hu]
    exact Submodule.zero_mem _
  have hm : firstEval w (tensorVecQ x u) ∈ (pencil h z).map (firstEval w) :=
    ⟨_,(mem_pencil_product _ _ _ _ hu).mpr ⟨he,hx⟩,rfl⟩
  rwa [firstEval_tensor,Submodule.smul_mem_iff _ hw] at hm


lemma NoProducts.three_targets (H : NoProducts h) (F : FinCase h)
    (hz : z ≠ 0) (hs : SourcesOn h z) (hu : Receives h z u) (hv : Receives h z v)
    (hw : Receives h z w) :
    ∃ t : V, t ≠ 0 ∧ ev t u = 0 ∧ ev t v = 0 ∧ ev t w = 0 := by
  obtain ⟨a,ha,ha',eu⟩ := hu
  obtain ⟨b,hb,hb',ev'⟩ := hv
  obtain ⟨c,hc,hc',ew⟩ := hw
  have hf := (Few.point a).union ((Few.point b).union (Few.point c))
  obtain ⟨d,hd,hn,hh⟩ := hf.avoid (plane_dim hz).ge
  have he := LinearMap.mem_ker.mp hd
  obtain ⟨y,hy,hi⟩ := Pencil.second_normal hn hz he
  have hr := H.drop F hz hn he (hs d he) hy
  obtain ⟨t,ht,ht'⟩ := EdgeRank.exists_annihilator _ (hr.trans_lt (by decide : 2 < 3))
  have aux {x : V} (hx : x ≠ 0) (h₁ : ev z x = 0) (h₂ : ray d ≠ ray x) :
      ev y x ≠ 0 := outside_cut hz hn he h₁ (Ne.symm h₂) hx hy hi
  exact ⟨t,ht,ht' _ (projected_target ha' eu (aux ha ha' (fun h => hh (Or.inl h)))),
    ht' _ (projected_target hb' ev' (aux hb hb' (fun h => hh (Or.inr (Or.inl h))))),
    ht' _ (projected_target hc' ew (aux hc hc' (fun h => hh (Or.inr (Or.inr h)))))⟩

theorem NoProducts.line_image (H : NoProducts h) (F : FinCase h) (hp : NoPred h)
    (hz : z ≠ 0) (hs : SourcesOn h z) : ∃ w, Sends h z w := by
  obtain ⟨a,b,ha,hb,hi⟩ := two_of_rank (plane_dim hz).ge
  have h₁ := LinearMap.mem_ker.mp ha
  have h₂ := LinearMap.mem_ker.mp hb
  obtain ⟨u,hu,eu⟩ := hs _ h₁
  obtain ⟨v,hv,ev'⟩ := hs _ h₂
  have hj := target_li hp (pairLI_left_ne hi) (pairLI_right_ne hi) hu hv hi eu ev'
  refine ⟨normal u v,hz,normal_ne hj,hs,?_⟩
  intro x y hx hx' he
  obtain ⟨t,ht,tu,tv,ty⟩ := H.three_targets F hz hs ⟨a,pairLI_left_ne hi,h₁,eu⟩
    ⟨b,pairLI_right_ne hi,h₂,ev'⟩ ⟨x,hx,hx',he⟩
  exact ray_ev_zero (normal_unique hj ht tu tv) ty

def Exit (h : TwoQuditOp 3) (A : V → Prop) (u : V) : Prop :=
  A u ∧ ∃ v, v ≠ 0 ∧ tensorVecQ u v ∈ opKerQ h ∧ ¬ A v

theorem FinCase.many_exits (F : FinCase h) (hp : NoPred h) {A : V → Prop}
    (hm : ¬ Few A) (hs : ∀ x, x ≠ 0 → A x → HasSucc h x) : ¬ Few (Exit h A) := by
  intro hf
  have cut_short (n : ℕ) : Few fun x => A x ∧ ¬ Starts h n x := by
    induction n with
    | zero => exact Few.no_points fun _ hx ht => ht.2 (starts_zero hx)
    | succ n ih =>
      apply (hf.union (Few.from_targets hp ih)).mono
      rintro x hx ⟨ha,hh⟩
      obtain ⟨v,hv,he⟩ := hs x hx ha
      by_cases hm : A v
      · exact Or.inr ⟨v,hv,⟨hm,fun ht => hh (starts_prepend hx he ht)⟩,he⟩
      · exact Or.inl ⟨ha,v,hv,he,hm⟩
  obtain ⟨n,hn⟩ := not_forall.mp F.finite
  apply hm
  apply (cut_short n).mono
  rintro _ _ ha
  refine ⟨ha,?_⟩
  rintro ⟨p,_⟩
  exact hn (isFF1DOpenQ_mono (Nat.le_succ n) (QRecord.path_ff p))

lemma FinCase.exits_to_line (F : FinCase h) (hp : NoPred h) {A : V → Prop}
    (hm : ¬ Few A) (hs : ∀ x, x ≠ 0 → A x → HasSucc h x)
    (he : ∀ y, y ≠ 0 → HasPred h y → ¬ A y → ev z y = 0) :
    ¬ Few fun x => A x ∧ ∃ y, y ≠ 0 ∧ ev z y = 0 ∧ tensorVecQ x y ∈ opKerQ h := by
  intro hf
  apply F.many_exits hp hm hs
  apply hf.mono
  rintro x hx ⟨ha,y,hy,hxy,hn⟩
  exact ⟨ha,y,hy,he y hy ⟨x,hx,hxy⟩ hn,hxy⟩

end
end QR3
end PU2
