module

public import PU2.QutritRank3SquareBounds

@[expose] public section


/-!
# Binary returns and spanning by actual edges

Suppose each binary direction has a unique successor. The relation of
return to the binary plane in two steps is single-valued on directions.
Indeed two different return targets would span that plane and produce
an immediate two-cycle. The same uniqueness holds for one step.

In either case infinitely many binary rays are missed by returns.
Otherwise the exceptional rays at every finite depth form a finite set,
contradicting the existence of a death length. On any such infinite
family, the successors span all of V and the products span the entire
four-dimensional restricted pair space. No rational parametrization is
needed.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

variable {A : V → Prop}

/-- Uniqueness up to rays for a directed relation with a positive
length realization in the product graph. -/
structure ReturnMap (h : TwoQuditOp 3) (z : V) (R : V → V → Prop) : Prop where
  unique : ∀ u v x y, u ≠ 0 → v ≠ 0 → x ≠ 0 → y ≠ 0 →
    ev z u = 0 → ev z v = 0 → R u x → R v y → ray u = ray v → ray x = ray y
  extend : ∀ u x, u ≠ 0 → x ≠ 0 → R u x → ∀ n,
    Starts (revOp h) n u → Starts (revOp h) (n+1) x

namespace ReturnMap
variable {R : V → V → Prop}

lemma finite_step (T : ReturnMap h z R) (ha : Few A) :
    Few fun v => ∃ u, u ≠ 0 ∧ ev z u = 0 ∧ A u ∧ R u v := by
  have hf : Few fun u => ev z u = 0 ∧ A u := ha.mono fun _ _ ha => ha.2
  apply hf.transfer R
  · rintro _ _ ⟨u,hu,he,ha,hr⟩
    exact ⟨u,hu,⟨he,ha⟩,hr⟩
  · exact fun _ _ _ _ hu hv hx hy ha hb => T.unique _ _ _ _ hu hv hx hy ha.1 hb.1

lemma misses (T : ReturnMap h z R) (F : FinCase h) (hz : z ≠ 0)
    (hr : ∀ v, v ≠ 0 → ev z v = 0 → ¬ A v → ∃ u, u ≠ 0 ∧ ev z u = 0 ∧ R u v) :
    ¬ Few fun v => ev z v = 0 ∧ A v := by
  intro hf
  have hd (n : ℕ) : Few fun x => ev z x = 0 ∧ ¬ Starts (revOp h) n x := by
    induction n with
    | zero => exact Few.no_points fun _ hx hh => hh.2 (starts_zero hx)
    | succ n ih =>
      apply (hf.union (T.finite_step ih)).mono
      rintro v hv ⟨he,hn⟩
      by_cases ha : A v
      · exact Or.inl ⟨he,ha⟩
      obtain ⟨u,hu,hm,ht⟩ := hr v hv he ha
      exact Or.inr ⟨u,hu,hm,⟨hm,fun hs => hn (T.extend _ _ hu hv ht _ hs)⟩,ht⟩
  obtain ⟨m,hm⟩ := not_forall.mp F.reverse.finite
  have ht := (hd m).union (few_starts_at_death hm (Nat.le_succ _))
  obtain ⟨v,hv,_,hn⟩ := ht.avoid (plane_dim hz).ge
  exact hn (or_iff_not_imp_right.mpr fun hh => ⟨LinearMap.mem_ker.mp hv,hh⟩)

end ReturnMap

lemma SimpleOut.unique (H : SimpleOut h z) (hu : u ≠ 0) (hz : ev z u = 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (he : tensorVecQ u x ∈ opKerQ h)
    (hf : tensorVecQ u y ∈ opKerQ h) : ray x = ray y := by
  have hl : succ h u = ray x := line_rank (H u hu hz) hx he
  exact (ray_of_mem hy (hl ▸ (show y ∈ succ h u from hf))).symm

def backTwo (h : TwoQuditOp 3) (z u x : V) : Prop :=
  ev z x = 0 ∧ ∃ v, v ≠ 0 ∧ tensorVecQ u v ∈ opKerQ h ∧ tensorVecQ v x ∈ opKerQ h

lemma Square.second_unique (H : Square h z) (hs : SimpleOut h z)
    (hu : u ≠ 0) (hz : ev z u = 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (he : backTwo h z u x) (hf : backTwo h z u y) : ray x = ray y := by
  obtain ⟨h₁,v,hv,hv',hex⟩ := he
  obtain ⟨h₂,w,hw,hw',hey⟩ := hf
  have hh := hs.unique hu hz hv hw hv' hw'
  have he' : tensorVecQ v y ∈ opKerQ h := ray_edge hey hh.symm rfl
  by_contra hn
  obtain ⟨a,b,hab⟩ := mix_of_mem (li_of_ne_ray hx hy hn) H.rank
    (mem_binary.mpr h₁) (mem_binary.mpr h₂) (mem_binary.mpr hz)
  apply no_two_cycle H.base.finite hu hv hv'
  rw [hab,tensor_add_right,tensor_scale_right,tensor_scale_right]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hex) (Submodule.smul_mem _ _ he')

lemma Square.one_map (_H : Square h z) (hs : SimpleOut h z) :
    ReturnMap h z (fun u v => tensorVecQ u v ∈ opKerQ h) := by
  constructor
  · intro u v x y hu _ hx hy h₁ _ he hf hr
    exact hs.unique hu h₁ hx hy he (ray_edge hf hr.symm rfl)
  · intro u x _ hx he _ hstart
    exact starts_prepend hx ((edge_rev _ _ _).mpr he) hstart

lemma Square.two_map (H : Square h z) (hs : SimpleOut h z) : ReturnMap h z (backTwo h z) := by
  constructor
  · rintro u v x y hu _ hx hy h₁ _ he ⟨hm,w,hw,h₃,h₄⟩ hr
    exact H.second_unique hs hu h₁ hx hy he ⟨hm,w,hw,ray_edge h₃ hr.symm rfl,h₄⟩
  · rintro u x _ hx ⟨_,v,hv,he,hf⟩ n hstart
    exact starts_mono (by omega : n+1 ≤ n+2) (starts_prepend hx ((edge_rev _ _ _).mpr hf)
      (starts_prepend hv ((edge_rev _ _ _).mpr he) hstart))

theorem Square.many_free (H : Square h z) (hs : SimpleOut h z) :
    ¬ Few fun v => ev z v = 0 ∧ FreeIn h z v := by
  apply (H.one_map hs).misses H.base H.nz
  intro v _ _ hn
  by_contra! he
  apply hn
  intro u hu hm
  by_contra hh
  exact he u hh hu hm

/-- A predecessor with no binary predecessor of its own. -/
def Clear (h : TwoQuditOp 3) (z v : V) : Prop :=
  ∃ p, p ≠ 0 ∧ tensorVecQ p v ∈ opKerQ h ∧ FreeIn h z p

theorem Square.many_second (H : Square h z) (hs : SimpleOut h z) :
    ¬ Few fun v => ev z v = 0 ∧ Clear h z v := by
  apply (H.two_map hs).misses H.base H.nz
  intro v _ he hn
  obtain ⟨p,hp,hm⟩ := H.factor.pred he
  by_contra! hh
  apply hn
  refine ⟨p,hp,hm,?_⟩
  intro u hu hmu
  by_contra hne
  exact hh u hne hu ⟨he,p,hp,hmu,hm⟩


lemma many_extra {A B : V → Prop} (ha : ¬ Few A)
    (hb : Few fun v => A v ∧ ¬ B v) : ¬ Few fun v => A v ∧ B v := by
  intro hh
  apply ha
  apply (hb.union hh).mono
  intro v _ hv
  by_cases h : B v
  · exact Or.inr ⟨hv,h⟩
  exact Or.inl ⟨hv,h⟩

lemma many_off (hz : z ≠ 0) (hm : ¬ Few fun x => ev z x = 0 ∧ A x)
    (hi : LinearIndependent ℂ ![z,w]) :
    ¬ Few fun x => ev z x = 0 ∧ (A x ∧ ev w x ≠ 0) := by
  have hf := Few.two_equations hz (pairLI_right_ne hi)
    (fun he => ne_ray_of_li hi (planes_same_normal hz (pairLI_right_ne hi) he))
  intro he
  apply hm
  apply (hf.union he).mono
  rintro x _ ⟨h₁,h₂⟩
  by_cases h : ev w x = 0
  · exact Or.inl ⟨h₁,h⟩
  exact Or.inr ⟨h₁,h₂,h⟩

theorem Square.successors_span (H : Square h z) (hs : SimpleOut h z)
    (hm : ¬ Few fun x => ev z x = 0 ∧ A x) {U : Submodule ℂ V}
    (hu : ∀ x y, x ≠ 0 → ev z x = 0 → A x → y ≠ 0 → tensorVecQ x y ∈ opKerQ h → y ∈ U) :
    U = ⊤ := by
  by_contra hn
  have hl := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hn)
  rw [finrank_top,Module.finrank_fin_fun] at hl
  obtain ⟨t,ht,he⟩ := EdgeRank.exists_annihilator U hl
  apply hm
  apply (H.reverse.factor.predecessors_span (simpleIn_rev.mpr hs) ht).mono
  rintro x hx ⟨hz,ha⟩
  obtain ⟨y,hy,hxy⟩ := H.factor.source hz
  exact ⟨hz,y,hy,he y (hu x y hx hz ha hy hxy),(edge_rev _ _ _).mpr hxy⟩

lemma Square.pairs_project (H : Square h z) (hs : SimpleOut h z)
    (hm : ¬ Few fun x => ev z x = 0 ∧ A x) {U : Submodule ℂ Pair}
    (hu : ∀ x y, x ≠ 0 → ev z x = 0 → A x → y ≠ 0 → tensorVecQ x y ∈ opKerQ h →
      tensorVecQ x y ∈ U) (hi : LinearIndependent ℂ ![z,w]) :
    U.map (firstEval w) = ⊤ := by
  apply H.successors_span hs (many_off H.nz hm hi)
  rintro x y hx hz ⟨ha,hw⟩ hy hxy
  have hh : firstEval w (tensorVecQ x y) ∈ U.map (firstEval w) :=
    ⟨_,hu x y hx hz ha hy hxy,rfl⟩
  rwa [firstEval_tensor,Submodule.smul_mem_iff _ hw] at hh

theorem Square.pairs_rank (H : Square h z) (hs : SimpleOut h z)
    (hm : ¬ Few fun x => ev z x = 0 ∧ A x) {U : Submodule ℂ Pair}
    (hu : ∀ x y, x ≠ 0 → ev z x = 0 → A x → y ≠ 0 → tensorVecQ x y ∈ opKerQ h →
      tensorVecQ x y ∈ U) : 4 ≤ Module.finrank ℂ U := by
  obtain ⟨x,hx,hz,ha⟩ := Few.exists_one hm
  obtain ⟨y,hy,hxy⟩ := H.factor.source hz
  obtain ⟨w,hw,hi⟩ := Pencil.second_normal hx H.nz hz
  have he := rank_map_ker U (firstEval w)
  rw [H.pairs_project hs hm hu hi,finrank_top,Module.finrank_fin_fun] at he
  have hp : U ⊓ LinearMap.ker (firstEval w) ≠ ⊥ := by
    intro hb
    have hmem : tensorVecQ x y ∈ U ⊓ LinearMap.ker (firstEval w) :=
      ⟨hu _ _ hx hz ha hy hxy,LinearMap.mem_ker.mpr (by rw [firstEval_tensor,hw,zero_smul])⟩
    rw [hb,Submodule.mem_bot] at hmem
    exact tensor_ne_zero hx hy hmem
  exact (Nat.add_le_add_left (Submodule.one_le_finrank_iff.mpr hp) 3).trans_eq he

theorem Square.pairs_span (H : Square h z) (hs : SimpleOut h z)
    (hm : ¬ Few fun x => ev z x = 0 ∧ A x) {U : Submodule ℂ Pair}
    (hu : ∀ x y, x ≠ 0 → ev z x = 0 → A x → y ≠ 0 → tensorVecQ x y ∈ opKerQ h →
      tensorVecQ x y ∈ U) : pencil h z ≤ U := by
  have hr := H.pairs_rank hs hm (U := pencil h z ⊓ U) (fun x y hx hz ha hy hxy =>
    ⟨(mem_pencil_product h z x y hy).mpr ⟨hxy,hz⟩,hu x y hx hz ha hy hxy⟩)
  have hh : Module.finrank ℂ (pencil h z) = 4 := (pencil_finrank _ _).symm.trans H.D2
  have hl : pencil h z ⊓ U ≤ pencil h z := inf_le_left
  have he := Submodule.eq_of_le_of_finrank_eq hl
    (le_antisymm (Submodule.finrank_mono hl) (hh.le.trans hr))
  exact he.ge.trans inf_le_right

end
end QR3
end PU2
