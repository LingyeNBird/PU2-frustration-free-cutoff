module

public import PU2.QutritRank4Clifford

@[expose] public section


/-!
# Mutual branching and the choice of a terminal side

Write Xb and aY for the two product planes. If a is outside X, a
successor of b forces at least four kernel dimensions on the first
plane spanned by a,b. A predecessor of a would do the same on the
second side. Their intersection would violate the binary bound.
-/

namespace PU2
namespace QBranch
open QBoundary QFront
open scoped BigOperators Matrix

noncomputable section

variable {h : TwoQuditOp 3}

def flipPair : Pair →ₗ[ℂ] Pair where
  toFun M p := M (p.2,p.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma flip_flip (M : Pair) : flipPair (flipPair M) = M := rfl

lemma flip_injective : Function.Injective flipPair :=
  Function.LeftInverse.injective flip_flip

lemma flip_tensor (x y : V) : flipPair (tensorVecQ x y) = tensorVecQ y x := by
  funext p
  exact mul_comm _ _

lemma flip_mem (h : TwoQuditOp 3) (M : Pair) :
    M ∈ opKerQ (revOp h) ↔ flipPair M ∈ opKerQ h := mem_opKerQ_revOp_iff _ _

lemma edge_rev (h : TwoQuditOp 3) (x y : V) :
    tensorVecQ x y ∈ opKerQ (revOp h) ↔ tensorVecQ y x ∈ opKerQ h := by
  rw [flip_mem,flip_tensor]

lemma first_flip (z : V) (M : Pair) : firstEval z (flipPair M) = lastEval z M := rfl
lemma last_flip (z : V) (M : Pair) : lastEval z (flipPair M) = firstEval z M := rfl

lemma flip_image (h : TwoQuditOp 3) (z : V) :
    (opKerQ (revOp h)).map (firstEval z) = (opKerQ h).map (lastEval z) := by
  apply le_antisymm
  · rintro _ ⟨M,hm,rfl⟩
    exact ⟨_,(flip_mem _ _).mp hm,rfl⟩
  · rintro _ ⟨M,hm,rfl⟩
    exact ⟨flipPair M,(flip_mem _ _).mpr hm,rfl⟩

lemma flip_image' (h : TwoQuditOp 3) (z : V) :
    (opKerQ (revOp h)).map (lastEval z) = (opKerQ h).map (firstEval z) := by
  rw [← flip_image,twice_rev]

def inLeft (h : TwoQuditOp 3) (z : V) : Submodule ℂ Pair :=
  opKerQ h ⊓ LinearMap.ker (firstEval z)

def inRight (h : TwoQuditOp 3) (z : V) : Submodule ℂ Pair :=
  opKerQ h ⊓ LinearMap.ker (lastEval z)

lemma flip_inLeft (h : TwoQuditOp 3) (z : V) :
    (inLeft (revOp h) z).map flipPair = inRight h z := by
  apply le_antisymm
  · rintro _ ⟨M,⟨hm,he⟩,rfl⟩
    exact ⟨(flip_mem _ _).mp hm,he⟩
  · rintro M ⟨hm,he⟩
    exact ⟨flipPair M,⟨(flip_mem _ _).mpr hm,he⟩,rfl⟩

lemma inLeft_rev_rank (h : TwoQuditOp 3) (z : V) :
    Module.finrank ℂ (inLeft (revOp h) z) = Module.finrank ℂ (inRight h z) := by
  rw [← flip_inLeft]
  exact ((inLeft (revOp h) z).equivMapOfInjective _ flip_injective).finrank_eq

lemma left_plus_image (h : TwoQuditOp 3) (z : V) :
    Module.finrank ℂ ((opKerQ h).map (firstEval z)) + Module.finrank ℂ (inLeft h z) =
      Module.finrank ℂ (opKerQ h) := Path.projection_rank _ _

lemma right_plus_image (h : TwoQuditOp 3) (z : V) :
    Module.finrank ℂ ((opKerQ h).map (lastEval z)) + Module.finrank ℂ (inRight h z) =
      Module.finrank ℂ (opKerQ h) := Path.projection_rank _ _

lemma left_dim (h : TwoQuditOp 3) (z : V) :
    Module.finrank ℂ (D h 2 z) = Module.finrank ℂ (inLeft h z) := by
  rw [pencil_finrank,pencil_eq_first]
  rfl

lemma joint_bound (hn : ¬ ∀ L, IsFF1DOpenQ h L) {z : V} (hz : z ≠ 0) :
    Module.finrank ℂ ↥(inLeft h z ⊓ inRight h z) ≤ 2 := by
  have hs : inLeft h z ⊓ inRight h z ≤
      opKerQ h ⊓ tensorSubspace (LinearMap.ker (ev z)) (LinearMap.ker (ev z)) := by
    rintro M ⟨⟨hm,hl⟩,_,hr⟩
    exact ⟨hm,(mem_tensorSubspace_iff_slices _ _ _).mpr
      ⟨fun i => LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp hl) i),
       fun i => LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp hr) i)⟩⟩
  exact (Submodule.finrank_mono hs).trans (binary_kernel_bound hn _ (plane_dim hz))

lemma sum_bound (h : TwoQuditOp 3) {x y : V} :
    Module.finrank ℂ ↥(inLeft h x ⊔ inRight h y) ≤ Module.finrank ℂ (opKerQ h) :=
  Submodule.finrank_mono (sup_le inf_le_left inf_le_left)

lemma at_most_seven (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) {z : V} (hz : z ≠ 0) :
    Module.finrank ℂ (inLeft h z) + Module.finrank ℂ (inRight h z) ≤ 7 := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.add_le_add ((sum_bound _).trans hk.le) (joint_bound hn hz)

/-- A plane and one point outside it already span the full ambient space. -/
lemma full_of_outside {S T : Submodule ℂ V} (hs : Module.finrank ℂ S = 2)
    (hle : S ≤ T) {u : V} (hm : u ∈ T) (ho : u ∉ S) : T = ⊤ := by
  have hlt : S < T := lt_of_le_of_ne hle (fun he => ho (he.symm ▸ hm))
  have he := Submodule.finrank_lt_finrank_of_lt hlt
  apply Submodule.eq_top_of_finrank_eq
  have hu := Submodule.finrank_le T
  rw [Module.finrank_fin_fun] at hu ⊢
  omega

lemma equation_at (S : Submodule ℂ V) (hs : Module.finrank ℂ S = 2)
    {x : V} (hx : x ∉ S) : ∃ z : V, S = LinearMap.ker (ev z) ∧ ev z x = 1 := by
  let P : Plane := ⟨S,hs⟩
  obtain ⟨v,_,hv⟩ := P.equation
  have hn : ev v x ≠ 0 := by
    intro hz
    exact hx (show x ∈ P.space by rw [hv,LinearMap.mem_ker]; exact hz)
  let z := (ev v x)⁻¹ • v
  have he (u : V) : ev z u = (ev v x)⁻¹ * ev v u := by
    rw [ev_comm,map_smul,smul_eq_mul,ev_comm u v]
  refine ⟨z,?_,(he x).trans (inv_mul_cancel₀ hn)⟩
  change P.space = _
  rw [hv]
  ext u
  rw [LinearMap.mem_ker,LinearMap.mem_ker,he]
  exact (mul_eq_zero_iff_left (inv_ne_zero hn)).symm

namespace BranchPair

def reverse (P : BranchPair h) : BranchPair (revOp h) where
  a := P.b
  b := P.a
  ha := P.hb
  hb := P.ha
  out_dim := by rw [succ_rev]; exact P.in_dim
  in_dim := by rw [pred_rev]; exact P.out_dim

lemma reverse_X (P : BranchPair h) : P.reverse.X = P.Y := pred_rev _ _
lemma reverse_Y (P : BranchPair h) : P.reverse.Y = P.X := succ_rev _ _

lemma reverse_disjoint (P : BranchPair h) (hi : P.a ∉ P.X) : P.reverse.a ∉ P.reverse.X := by
  rw [P.reverse_X]
  exact fun he => hi (P.incident.mpr he)

lemma reverse_incident (P : BranchPair h) (hi : P.a ∈ P.X) : P.reverse.a ∈ P.reverse.X := by
  rw [P.reverse_X]
  exact P.incident.mp hi

lemma independent_ab (P : BranchPair h) (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    LinearIndependent ℂ ![P.a,P.b] :=
  pairLI_flip (pair_of_outside P.hb (P.not_proportional hn))

lemma pred_a_small (P : BranchPair h) (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    Module.finrank ℂ (pred h P.a) ≤ 1 := by
  by_contra! hh
  obtain ⟨v,hv,h₁,h₂⟩ := plane_intersection hh P.out_dim.ge
  exact no_two_cycle hn hv P.ha h₁ h₂

lemma succ_b_small (P : BranchPair h) (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    Module.finrank ℂ (succ h P.b) ≤ 1 := by
  have he := P.reverse.pred_a_small (not_all_rev hn)
  rwa [show P.reverse.a = P.b from rfl,pred_rev] at he

lemma no_b_X (P : BranchPair h) (hn : ¬ ∀ L, IsFF1DOpenQ h L) {v : V}
    (hv : v ≠ 0) (h : tensorVecQ P.b v ∈ opKerQ h) : v ∉ P.X :=
  fun he => no_two_cycle hn P.hb hv h he

lemma no_Y_a (P : BranchPair h) (hn : ¬ ∀ L, IsFF1DOpenQ h L) {v : V}
    (hv : v ≠ 0) (h : tensorVecQ v P.a ∈ opKerQ h) : v ∉ P.Y :=
  fun he => no_two_cycle hn hv P.ha h he

/-- The line in X on the span of a and b. -/
lemma transverse (P : BranchPair h)
    (hi : P.a ∉ P.X) {z : V} (hz : z ≠ 0) :
    ∃ t ∈ P.X, t ≠ 0 ∧ ev z t = 0 ∧ LinearIndependent ℂ ![P.a,t] := by
  obtain ⟨t,ht,hx,h₀⟩ := plane_intersection P.in_dim.ge (plane_dim hz).ge
  have he := LinearMap.mem_ker.mp h₀
  have hu : ray t ≠ ray P.a := fun he => hi (ray_transfer he hx)
  exact ⟨t,hx,ht,he,li_of_ne_ray P.ha ht (Ne.symm hu)⟩

lemma four_in_left (P : BranchPair h) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hi : P.a ∉ P.X) {z : V} (hz : z ≠ 0) (ha : ev z P.a = 0)
    (hb : ev z P.b = 0) (he : HasSucc h P.b) :
    4 ≤ Module.finrank ℂ (inLeft h z) := by
  obtain ⟨t,ht,htn,hzt,hli⟩ := P.transverse hi hz
  obtain ⟨c,hc,hbc⟩ := he
  have htc : tensorVecQ t P.b ∈ inLeft h z := ⟨ht,first_eval_zero hzt⟩
  have hbc' : tensorVecQ P.b c ∈ inLeft h z := ⟨hbc,first_eval_zero hb⟩
  obtain ⟨w,hw,hw'⟩ := sep_eval (pairLI_flip (P.independent_ab hn))
  have hwt : ev w t ≠ 0 := by
    intro h0
    have hm := two_cuts_line P.ha ha hw'
      (li_of_ne_ray hz (Pencil.nonzero_ev hw) (by
        intro he
        have hh := ray_transfer he (LinearMap.mem_ker.mpr ((ev_comm _ _).trans hb))
        exact hw ((ev_comm _ _).trans (LinearMap.mem_ker.mp hh)))) hzt h0
    exact ne_ray_of_li hli (ray_of_mem htn hm).symm
  have hr := Path.projection_rank (inLeft h z) (firstEval w)
  have hr₁ : 2 ≤ Module.finrank ℂ ((inLeft h z).map (firstEval w)) :=
    rank_of_pair (edge_li hn P.hb hc hbc) (first_eval_image htc hwt) (first_eval_image hbc' hw)
  have hr₂ : 2 ≤ Module.finrank ℂ ↥(inLeft h z ⊓ LinearMap.ker (firstEval w)) :=
    first_rank_bound (Y := ⟨P.Y,P.out_dim⟩) P.ha
      (fun _ hy => ⟨⟨hy,first_eval_zero ha⟩,first_eval_zero hw'⟩)
  exact (Nat.add_le_add hr₁ hr₂).trans hr.le

theorem terminal_either (P : BranchPair h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hi : P.a ∉ P.X) :
    ¬ HasSucc h P.b ∨ ¬ HasPred h P.a := by
  by_contra! hh
  have hz := normal_ne (P.independent_ab hn)
  have hx := P.four_in_left hn hi hz (normal_left _ _) (normal_right _ _) hh.1
  have hy := P.reverse.four_in_left (not_all_rev hn) (P.reverse_disjoint hi)
    hz (normal_right _ _) (normal_left _ _) ((hasSucc_rev _ _).mpr hh.2)
  rw [inLeft_rev_rank] at hy
  exact (by decide : ¬ 4+4 ≤ 7) ((Nat.add_le_add hx hy).trans (at_most_seven hk hn hz))


lemma left_Y (P : BranchPair h) {z : V} (ha : ev z P.a ≠ 0) :
    P.Y ≤ (opKerQ h).map (firstEval z) :=
  fun _ hy => first_eval_image ((mem_succ _ _ _).mp hy) ha

lemma right_X (P : BranchPair h) {z : V} (hb : ev z P.b ≠ 0) :
    P.X ≤ (opKerQ h).map (lastEval z) :=
  fun _ hx => last_eval_image ((mem_pred _ _ _).mp hx) hb

lemma left_b (P : BranchPair h) {z : V} (hx : ¬ P.X ≤ LinearMap.ker (ev z)) :
    P.b ∈ (opKerQ h).map (firstEval z) := by
  obtain ⟨x,hm,hn⟩ := Set.not_subset.mp
    (show ¬ (P.X : Set V) ⊆ LinearMap.ker (ev z) from hx)
  exact first_eval_image ((mem_pred _ _ _).mp hm) (fun he => hn (LinearMap.mem_ker.mpr he))

lemma right_a (P : BranchPair h) {z : V} (hy : ¬ P.Y ≤ LinearMap.ker (ev z)) :
    P.a ∈ (opKerQ h).map (lastEval z) := by
  obtain ⟨x,hm,hn⟩ := Set.not_subset.mp
    (show ¬ (P.Y : Set V) ⊆ LinearMap.ker (ev z) from hy)
  exact last_eval_image ((mem_succ _ _ _).mp hm) (fun he => hn (LinearMap.mem_ker.mpr he))

lemma left_full (P : BranchPair h) (hi : P.a ∉ P.X) {z : V}
    (ha : ev z P.a ≠ 0) (hx : ¬ P.X ≤ LinearMap.ker (ev z)) :
    (opKerQ h).map (firstEval z) = ⊤ :=
  full_of_outside P.out_dim (P.left_Y ha) (P.left_b hx) (fun he => hi (P.incident.mpr he))

lemma left_rank_two (P : BranchPair h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hi : P.a ∉ P.X) {z : V}
    (ha : ev z P.a ≠ 0) (hx : ¬ P.X ≤ LinearMap.ker (ev z)) :
    Module.finrank ℂ (inLeft h z) = 2 := by
  have hr := left_plus_image h z
  rw [P.left_full hi ha hx,finrank_top,Module.finrank_fin_fun,hk] at hr
  omega

lemma left_rank_le_three (P : BranchPair h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    {z : V} (ha : ev z P.a ≠ 0) : Module.finrank ℂ (inLeft h z) ≤ 3 := by
  have hr := left_plus_image h z
  have hl := P.out_dim.ge.trans (Submodule.finrank_mono (P.left_Y ha))
  rw [hk] at hr
  omega

lemma left_Xb (P : BranchPair h) {z : V} (hx : P.X ≤ LinearMap.ker (ev z)) :
    P.X.map (makeLeft P.b) ≤ inLeft h z := by
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨hu,first_eval_zero (LinearMap.mem_ker.mp (hx hu))⟩

lemma Xb_rank (P : BranchPair h) :
    Module.finrank ℂ (P.X.map (makeLeft P.b)) = 2 :=
  (P.X.equivMapOfInjective _ (makeLeft_inj P.hb)).finrank_eq.symm.trans P.in_dim

lemma aY_rank (P : BranchPair h) :
    Module.finrank ℂ (P.Y.map (makeRight P.a)) = 2 :=
  (P.Y.equivMapOfInjective _ (makeRight_inj P.ha)).finrank_eq.symm.trans P.out_dim

lemma succ_b_bot (P : BranchPair h) (he : ¬ HasSucc h P.b) : succ h P.b = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  exact (show v = 0 from Classical.byContradiction (fun hn => he ⟨v,hn,hv⟩))

lemma pred_a_bot (P : BranchPair h) (he : ¬ HasPred h P.a) : pred h P.a = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  exact (show v = 0 from Classical.byContradiction (fun hn => he ⟨v,hn,hv⟩))

lemma first_Y_mem (P : BranchPair h) {M : Pair} (hm : M ∈ P.Y.map (makeRight P.a)) :
    M ∈ opKerQ h := by
  obtain ⟨_,hy,rfl⟩ := hm
  exact hy

lemma last_X_mem (P : BranchPair h) {M : Pair} (hm : M ∈ P.X.map (makeLeft P.b)) :
    M ∈ opKerQ h := by
  obtain ⟨_,hx,rfl⟩ := hm
  exact hx

end BranchPair

end
end QBranch
end PU2
