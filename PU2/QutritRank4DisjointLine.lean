module

public import PU2.QutritRank4DoubleCuts

@[expose] public section


/-!
# A single residual line for disjoint branch planes

If contraction off X has image Y, the pairs lying in X ⊗ Y form a
line. Their nonzero row directions admit only b as possible successor.
When X equals Y a row can be taken outside the plane of a,b.
-/

namespace PU2
namespace QBranch
open QBoundary QFront
open scoped BigOperators Matrix

noncomputable section

lemma row_direction {M : Pair} {v : V} (hr : ∀ i, rowAt i M ∈ ray v) :
    ∃ u : V, M = tensorVecQ u v := by
  have he (i : Fin 3) : ∃ c : ℂ, c • v = rowAt i M := Submodule.mem_span_singleton.mp (hr i)
  choose u hu using he
  exact ⟨u,funext fun p => (congrFun (hu p.1) p.2).symm⟩

lemma nonzero_row {M : Pair} (hn : M ≠ 0) : ∃ i, rowAt i M ≠ 0 := by
  by_contra! he
  exact hn (funext fun p => congrFun (he p.1) p.2)

lemma row_coordinate (M : Pair) (i : Fin 3) : firstEval (unitV i) M = rowAt i M := by
  funext j
  exact unit_eval (colAt j M) _

lemma col_coordinate (M : Pair) (j : Fin 3) : lastEval (unitV j) M = colAt j M := by
  funext i
  exact unit_eval (rowAt i M) _

lemma first_eval_sub (z w : V) (M : Pair) :
    firstEval (z-w) M = firstEval z M - firstEval w M := by
  funext i
  exact sub_dotProduct z w (colAt i M)

lemma first_eval_smul (z : V) (c : ℂ) (M : Pair) : firstEval (c • z) M = c • firstEval z M := by
  funext i
  exact smul_dotProduct c z (colAt i M)

lemma ev_swap_pair (z w : V) (M : Pair) :
    ev z (lastEval w M) = ev w (firstEval z M) := by
  simp only [ev_apply,lastEval,firstEval,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

namespace BranchPair

variable {h : TwoQuditOp 3} {P : BranchPair h}

/-- Normalized equations for X and Y, together with the only remaining
rank choice after the full-image case. -/
structure Residual (P : BranchPair h) where
  hk : Module.finrank ℂ (opKerQ h) = 5
  hn : ¬ ∀ L, IsFF1DOpenQ h L
  hi : P.a ∉ P.X
  α : V
  β : V
  kerX : P.X = LinearMap.ker (ev α)
  kerY : P.Y = LinearMap.ker (ev β)
  normX : ev α P.a = 1
  normY : ev β P.b = 1
  small : QFront.image h α = P.Y

namespace Residual

lemma X_zero (D : P.Residual) (u : V) : ev D.α u = 0 ↔ u ∈ P.X := by
  rw [D.kerX,LinearMap.mem_ker]

lemma Y_zero (D : P.Residual) (v : V) : ev D.β v = 0 ↔ v ∈ P.Y := by
  rw [D.kerY,LinearMap.mem_ker]

lemma out_b (D : P.Residual) : P.b ∉ P.Y := fun he => D.hi (P.incident.mpr he)

lemma left_three (D : P.Residual) : Module.finrank ℂ (inLeft h D.α) = 3 :=
  double_rank_three D.hk ((congrArg (fun U : Submodule ℂ V => Module.finrank ℂ U)
    D.small).trans P.out_dim)

lemma left_cut (D : P.Residual) {M : Pair} (hm : M ∈ opKerQ h) :
    firstEval D.α M ∈ P.Y := D.small ▸ image_contains h D.α hm

lemma right_cut (D : P.Residual) {M : Pair} (hm : M ∈ opKerQ h) :
    lastEval D.β M ∈ P.X := by
  rw [← D.X_zero,ev_swap_pair]
  exact (D.Y_zero _).mpr (D.left_cut hm)

lemma right_plane (D : P.Residual) :
    (inLeft h D.α).map (lastEval D.β) = P.X := by
  apply le_antisymm
  · rintro _ ⟨M,hm,rfl⟩
    exact D.right_cut hm.1
  · intro u hu
    have he : tensorVecQ u P.b ∈ inLeft h D.α :=
      ⟨hu,first_eval_zero ((D.X_zero _).mpr hu)⟩
    exact last_eval_image he (by rw [D.normY]; exact one_ne_zero)

def line (D : P.Residual) := inLeft h D.α ⊓ LinearMap.ker (lastEval D.β)

lemma rank_line (D : P.Residual) : Module.finrank ℂ D.line = 1 := by
  have hr := Path.projection_rank (inLeft h D.α) (lastEval D.β)
  rw [D.right_plane,D.left_three,show Module.finrank ℂ P.X = 2 from P.in_dim] at hr
  exact (show ∀ m : ℕ, 2+m = 3 → m = 1 by omega) _ hr

lemma has_pair (D : P.Residual) : ∃ M ∈ D.line, M ≠ 0 := by
  have he := D.rank_line
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  intro ht
  rw [ht,finrank_bot] at he
  omega

lemma pair_in_line (D : P.Residual) {u v : V} (hu : u ∈ P.X) (hv : v ∈ P.Y)
    (he : tensorVecQ u v ∈ opKerQ h) : tensorVecQ u v ∈ D.line :=
  ⟨⟨he,first_eval_zero ((D.X_zero _).mpr hu)⟩,last_eval_zero ((D.Y_zero _).mpr hv)⟩

lemma contract_Y (D : P.Residual) {M : Pair} (hm : M ∈ D.line) (w : V) :
    firstEval w M ∈ P.Y := by
  rw [← D.Y_zero,← ev_swap_pair,LinearMap.mem_ker.mp hm.2,map_zero]

lemma row_Y (D : P.Residual) {M : Pair} (hm : M ∈ D.line) (i : Fin 3) :
    rowAt i M ∈ P.Y := by rw [← row_coordinate]; exact D.contract_Y hm _

lemma row_line (D : P.Residual) {M : Pair} (hm : M ∈ D.line) {w : V}
    (hn : firstEval w M ≠ 0) {u q : V} (hu : u ≠ 0) (hq : q ≠ 0)
    (he : tensorVecQ u q ∈ D.line) : ray q = ray (firstEval w M) := by
  have hs := Fork.generic_line D.rank_line.le (tensor_ne_zero hu hq) he
  rw [hs] at hm
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hm
  apply Eq.symm
  apply ray_of_mem hn
  rw [map_smul,firstEval_tensor]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (ray_mem _))

lemma subtract_b (D : P.Residual) (q : V) : q - ev D.β q • P.b ∈ P.Y := by
  rw [← D.Y_zero,map_sub,map_smul,D.normY,smul_eq_mul,mul_one,sub_self]

lemma subtract_a (D : P.Residual) (u : V) : u - ev D.α u • P.a ∈ P.X := by
  rw [← D.X_zero,map_sub,map_smul,D.normX,smul_eq_mul,mul_one,sub_self]

/-- If the row has an outgoing edge off b, project it onto X ⊗ Y.
The resulting product must generate the residual line. Either factor
would then give a loop at the row direction. -/
theorem only_b (D : P.Residual) {M : Pair} (hm : M ∈ D.line) {w : V}
    (hn : firstEval w M ≠ 0) : succ h (firstEval w M) ≤ ray P.b := by
  let v := firstEval w M
  have hv : v ∈ P.Y := D.contract_Y hm w
  intro q hq
  have he : tensorVecQ v q ∈ opKerQ h := hq
  by_contra hbad
  have hqn : q ≠ 0 := fun hz => hbad (hz.symm ▸ Submodule.zero_mem _)
  by_cases hx : v ∈ P.X
  · let r := q - ev D.β q • P.b
    have hr : r ≠ 0 := by
      intro hh
      exact hbad (Submodule.mem_span_singleton.mpr ⟨_,(sub_eq_zero.mp hh).symm⟩)
    have hvr : tensorVecQ v r ∈ opKerQ h := by
      unfold r
      rw [tensor_sub_right,tensor_scale_right]
      exact Submodule.sub_mem _ he (Submodule.smul_mem _ _ ((mem_pred _ _ _).mp hx))
    have hr' := D.row_line hm hn hn hr (D.pair_in_line hx (D.subtract_b q) hvr)
    exact no_loop D.hn hn (ray_edge hvr rfl hr')
  · have hqY : q ∈ P.Y := by
      have ht := D.left_cut he
      rw [firstEval_tensor] at ht
      exact (P.Y.smul_mem_iff (mt (D.X_zero _).mp hx)).mp ht
    let u := v - ev D.α v • P.a
    have hu : u ≠ 0 := by
      intro h0
      have hr : ray v = ray P.a := ray_of_mem hn
        (Submodule.mem_span_singleton.mpr ⟨_,(sub_eq_zero.mp h0).symm⟩)
      exact P.a_outside D.hn (ray_transfer hr hv)
    have huq : tensorVecQ u q ∈ opKerQ h := by
      unfold u
      rw [tensor_sub_left,tensor_scale_left]
      exact Submodule.sub_mem _ he (Submodule.smul_mem _ _ ((mem_succ _ _ _).mp hqY))
    have hr := D.row_line hm hn hu hqn (D.pair_in_line (D.subtract_a v) hqY huq)
    exact no_loop D.hn hn (ray_edge he rfl hr)

def AB (D : P.Residual) := Plane.through (P.independent_ab D.hn)

lemma a_AB (D : P.Residual) : P.a ∈ D.AB.space := Plane.through_left _
lemma b_AB (D : P.Residual) : P.b ∈ D.AB.space := Plane.through_right _

lemma distinct_Y (D : P.Residual) : P.Y ≠ D.AB.space :=
  fun he => D.out_b (he.symm ▸ D.b_AB)

lemma product_not_AB (D : P.Residual) (heq : P.X = P.Y)
    {u v : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (hm : tensorVecQ u v ∈ D.line) : v ∉ D.AB.space := by
  intro hv'
  have hx := LinearMap.mem_ker.mp hm.1.2
  rw [firstEval_tensor] at hx
  have huX := (D.X_zero _).mp ((smul_eq_zero.mp hx).resolve_right hv)
  have hy := LinearMap.mem_ker.mp hm.2
  rw [lastEval_tensor] at hy
  have hvY := (D.Y_zero _).mp ((smul_eq_zero.mp hy).resolve_right hu)
  have hli : LinearIndependent ℂ ![P.b,v] :=
    li_of_ne_ray P.hb hv (fun hh => D.out_b (ray_transfer hh.symm hvY))
  obtain ⟨c,d,ha⟩ := mix_of_mem hli D.AB.rank D.b_AB hv' D.a_AB
  have hua : tensorVecQ u P.a ∈ opKerQ h := by
    rw [ha,tensor_add_right,tensor_scale_right,tensor_scale_right]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ ((mem_pred _ _ _).mp huX))
      (Submodule.smul_mem _ _ hm.1.1)
  exact no_two_cycle D.hn hu P.ha hua ((mem_succ _ _ _).mp (show u ∈ P.Y from heq ▸ huX))

lemma row_outside (D : P.Residual) {M : Pair} (hm : M ∈ D.line) (hn : M ≠ 0)
    (heq : P.X = P.Y) : ∃ i, rowAt i M ∉ D.AB.space := by
  by_contra! hall
  obtain ⟨j,hj⟩ := nonzero_row hn
  have hline := plane_intersection_line (A := ⟨P.Y,P.out_dim⟩) (B := D.AB)
    D.distinct_Y hj (D.row_Y hm j) (hall j)
  obtain ⟨u,hu⟩ := row_direction (M := M) (v := rowAt j M) (by
    intro i
    rw [← hline]
    exact ⟨D.row_Y hm i,hall i⟩)
  have hun : u ≠ 0 := by intro he; rw [hu,he,tensor_zero_l] at hn; contradiction
  exact D.product_not_AB heq hun hj (hu ▸ hm) (hall j)

lemma choose_row (D : P.Residual) {M : Pair} (hm : M ∈ D.line) (hn : M ≠ 0) :
    ∃ i, rowAt i M ≠ 0 ∧ (P.X = P.Y → rowAt i M ∉ D.AB.space) := by
  by_cases heq : P.X = P.Y
  · obtain ⟨i,hi⟩ := D.row_outside hm hn heq
    exact ⟨i,fun h0 => hi (h0.symm ▸ Submodule.zero_mem _),fun _ => hi⟩
  · obtain ⟨i,hi⟩ := nonzero_row hn
    exact ⟨i,hi,fun h => (heq h).elim⟩

lemma select (D : P.Residual) :
    ∃ (M : Pair) (w : V), M ∈ D.line ∧ ev w P.a = 0 ∧ firstEval w M ≠ 0 ∧
      (P.X = P.Y → firstEval w M ∉ D.AB.space) := by
  obtain ⟨M,hm,hn⟩ := D.has_pair
  obtain ⟨i,hi,he⟩ := D.choose_row hm hn
  let w := unitV i - ev (unitV i) P.a • D.α
  have ha : ev w P.a = 0 := by
    rw [ev_comm]
    unfold w
    rw [map_sub,map_smul,ev_comm P.a D.α,D.normX,smul_eq_mul,mul_one,ev_comm,sub_self]
  have hh : firstEval w M = rowAt i M := by
    unfold w
    rw [first_eval_sub,first_eval_smul,LinearMap.mem_ker.mp hm.1.2,smul_zero,sub_zero,
      row_coordinate]
  exact ⟨M,w,hm,ha,hh.symm ▸ hi,fun heq => hh.symm ▸ he heq⟩

/-- The second cut is chosen off the a-block. -/
structure Test (D : P.Residual) where
  M : Pair
  w : V
  mem : M ∈ D.line
  wa : ev w P.a = 0
  nonzero : firstEval w M ≠ 0
  outside : P.X = P.Y → firstEval w M ∉ D.AB.space

lemma test_exists (D : P.Residual) : Nonempty D.Test := by
  obtain ⟨M,w,hm,ha,hv,he⟩ := D.select
  exact ⟨⟨M,w,hm,ha,hv,he⟩⟩

namespace Test
variable {D : P.Residual}

def v (T : D.Test) := firstEval T.w T.M

lemma nv (T : D.Test) : T.v ≠ 0 := T.nonzero
lemma v_Y (T : D.Test) : T.v ∈ P.Y := D.contract_Y T.mem _
lemma v_succ (T : D.Test) : succ h T.v ≤ ray P.b := D.only_b T.mem T.nonzero

lemma bv_li (T : D.Test) : LinearIndependent ℂ ![P.b,T.v] :=
  li_of_ne_ray P.hb T.nv (fun he => D.out_b (ray_transfer he.symm T.v_Y))

def B (T : D.Test) : Plane := Plane.through T.bv_li

lemma b_B (T : D.Test) : P.b ∈ T.B.space := Plane.through_left _
lemma v_B (T : D.Test) : T.v ∈ T.B.space := Plane.through_right _

lemma a_not_B (T : D.Test) (he : P.X = P.Y) : P.a ∉ T.B.space := by
  intro ha
  have hh := T.B.eq_of_points D.AB (P.independent_ab D.hn) ha T.b_B D.a_AB D.b_AB
  exact T.outside he (hh ▸ T.v_B)

lemma nw (T : D.Test) : T.w ≠ 0 := by
  intro he
  apply T.nonzero
  ext i
  simp [he,firstEval]

lemma w_active (T : D.Test) : ¬ P.X ≤ LinearMap.ker (ev T.w) := by
  intro he
  apply T.nonzero
  rw [first_zero_iff]
  have hh := (first_zero_iff _ _).mp (LinearMap.mem_ker.mp T.mem.1.2)
  rw [← D.kerX] at hh
  exact hh.trans he

end Test
end Residual
end BranchPair
end
end QBranch
end PU2
