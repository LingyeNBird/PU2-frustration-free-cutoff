module

public import PU2.QutritRank3G10BinaryCutBranch

@[expose] public section


/-!
# Choosing the two starting coordinates at a binary branch

Take a second row vanishing on the left at a, and normalize the
third on the pair aa. The two last evaluations after subtracting
the first evaluation of the third row form a basis of the covectors
killing a. They distinguish the two possible predecessor charts.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module
variable {a b p q : V} {R S J K : Pair}

lemma table_change (T : Table h z R S) (hw : w ≠ 0) (he : ray z = ray w)
    (c : ℂ) : Table h w R (S - c • R) := by
  obtain ⟨u,rfl⟩ := scalar_of_ray he
  have hu : u ≠ 0 := fun he => hw (by rw [he,zero_smul])
  refine ⟨T.sq.base.from_square hw (row_ray T.sq.row he he),T.fst,
    (rowSpaceQ h).sub_mem T.snd ((rowSpaceQ h).smul_mem _ T.fst),?_⟩
  intro i j k hh
  have h₁ : (i*u*u) • tensorVecQ z z + (j-k*c) • R + k • S = 0 := by
    rw [← hh]
    simp only [tensor_scale_left,tensor_scale_right,smul_sub,smul_smul,sub_smul,mul_assoc]
    abel
  obtain ⟨hi,hj,hk⟩ := T.cancel _ _ _ h₁
  rw [hk,zero_mul,sub_zero] at hj
  exact ⟨(mul_eq_zero.mp (mul_eq_zero.mp hi |>.resolve_right hu)).resolve_right hu,hj,hk⟩

structure AtBranch (h : TwoQuditOp 3) (z a : V) (R S : Pair) : Prop where
  table : Table h z R S
  na : a ≠ 0
  az : ev a z = 0
  out : Branches h a
  clear : firstEval a R = 0
  unit : ev a (firstEval a S) = 1

lemma at_branch (A : Square h z) (ha : a ≠ 0) (hz : ev z a = 0) (hb : Branches h a) :
    ∃ R S, AtBranch h z a R S := by
  have hh := (ev_comm _ _).trans hz
  obtain ⟨R,hr,hf,hn⟩ := A.second_left hh hb
  obtain ⟨S,T⟩ := A.table_of_second hr
    (pair_of_outside A.factor.nz (fun he => hn (Submodule.mem_span_singleton.mp he)))
  have he : ev a (firstEval a S) ≠ 0 := by
    intro ht
    exact no_loop A.base.finite ha ((T.edge _ _).mpr ⟨by rw [hz,zero_mul],by rw [hf,map_zero],ht⟩)
  refine ⟨_,_,OnlySquare.scale T (one_ne_zero : (1 : ℂ) ≠ 0) (inv_ne_zero he),ha,hh,hb,?_,?_⟩
  · rwa [one_smul]
  rw [map_smul,map_smul,smul_eq_mul,inv_mul_cancel₀ he]

namespace AtBranch
variable (H : AtBranch h z a R S)
include H

lemma unit' : ev a (lastEval a S) = 1 := by rw [ev_swap_pair,H.unit]

lemma clear' : ev a (lastEval a R) = 0 := by rw [ev_swap_pair,H.clear,map_zero]

lemma end_ne : lastEval a R ≠ 0 := by
  intro he
  have H₁ := root H.table.sq.base H.na H.out
  obtain ⟨c,hc⟩ := two_incoming H.table.sq.base H₁.rank H.table.sq.row H.table.sq.factor.nz
    (H.table.sq.factor.last ((ev_comm _ _).trans H.az)) H.table.fst he
  have ht := H.table.cancel c (-1) 0 (by rw [hc,neg_one_smul,zero_smul,add_zero,add_neg_cancel])
  exact (by norm_num : (-1 : ℂ) ≠ 0) ht.2.1

lemma independent : LinearIndependent ℂ ![lastEval a R,firstEval a S - lastEval a S] := by
  apply pair_of_outside H.end_ne
  intro he
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp he
  have hz := (ev_comm _ _).trans H.az
  obtain ⟨v,hv,hva⟩ := H.table.sq.factor.pred hz
  have hh := (H.table.edge' _ _).mp hva
  have ht := congrArg (ev v) hc
  rw [map_smul,map_sub,hh.2.1,hh.2.2,smul_zero,sub_zero] at ht
  exact no_two_cycle H.table.sq.base.finite hv H.na hva ((H.table.edge _ _).mpr
    ⟨by rw [hz,zero_mul],by rw [H.clear,map_zero],ht.symm⟩)

lemma expand :
    ∃ c d : ℂ, z = c • lastEval a R + d • (firstEval a S - lastEval a S) :=
  mix_of_mem H.independent (plane_dim H.na) (LinearMap.mem_ker.mpr H.clear')
    (LinearMap.mem_ker.mpr (by rw [map_sub,H.unit,H.unit',sub_self])) (LinearMap.mem_ker.mpr H.az)

end AtBranch

lemma axes_with_a (hi : LinearIndependent ℂ ![x,z]) (hx : ev a x = 0)
    (hz : ev a z = 0) (hy : ev a y = 1) :
    ∃ E : Axes z, E.a = a ∧ E.x = x ∧ E.y = y := by
  have h₁ : LinearIndependent ℂ ![x,y,z] := by
    apply triple_of_cancel
    intro r s t he
    have ht := congrArg (ev a) he
    rw [map_add,map_add,map_smul,map_smul,map_smul,hx,hy,hz,smul_zero,smul_zero,zero_add,
      add_zero,smul_eq_mul,mul_one,map_zero] at ht
    rw [ht,zero_smul,add_zero] at he
    have hh := LinearIndependent.pair_iff.mp hi _ _ he
    exact ⟨hh.1,ht,hh.2⟩
  obtain ⟨E,hx',hy'⟩ := Axes.of_forms h₁
  refine ⟨E,?_,hx',hy'⟩
  apply QSkew.frame_eq E.forms
  · exact E.xa.trans ((ev_comm _ _).trans (by change ev a E.x = 0; rw [hx',hx])).symm
  · exact E.ya.trans ((ev_comm _ _).trans (by change ev a E.y = 1; rw [hy',hy])).symm
  exact E.za.trans ((ev_comm _ _).trans hz).symm


structure Chart (h : TwoQuditOp 3) (z : V) (E : Axes z) (R S : Pair) : Prop where
  only : OnlySquare h z
  table : Table h z R S
  clear : firstEval E.a R = 0
  unit : firstEval E.a S = E.y
  branch : Branches h E.a
  ends : (lastEval E.a R = E.x ∧ lastEval E.a S = E.y - z) ∨
    (lastEval E.a R = z ∧ lastEval E.a S = E.y - E.x)

theorem branch_axes (A : OnlySquare h z) (ha : a ≠ 0) (hz : ev z a = 0) (hb : Branches h a) :
    ∃ w, ∃ E : Axes w, ∃ R S, E.a = a ∧ ray z = ray w ∧ Chart h w E R S := by
  obtain ⟨R,S,H⟩ := at_branch A.sq ha hz hb
  obtain ⟨c,d,he⟩ := H.expand
  have hv : ev a (firstEval a S - lastEval a S) = 0 := by
    rw [map_sub,H.unit,H.unit',sub_self]
  by_cases hd : d = 0
  · rw [hd,zero_smul,add_zero] at he
    have hr : ray z = ray (lastEval a R) := ray_of_mem A.sq.nz (Submodule.mem_span_singleton.mpr ⟨c,he.symm⟩)
    obtain ⟨E,ea,ex,ey⟩ := axes_with_a (pairLI_flip H.independent) hv H.clear' H.unit
    have T := table_change H.table H.end_ne hr 0
    rw [zero_smul,sub_zero] at T
    refine ⟨_,E,_,_,ea,hr,only_rescale A H.end_ne hr,T,by rw [ea,H.clear],by rw [ea,ey],
      by rw [ea]; exact hb,Or.inr ?_⟩
    simp only [ea,ey,ex,sub_sub_cancel,and_self]
  let w := d⁻¹ • z
  have hw : w ≠ 0 := smul_ne_zero (inv_ne_zero hd) A.sq.nz
  have hr : ray z = ray w := (ray_scale (inv_ne_zero hd)).symm
  let k := d⁻¹ * c
  have hw' : w = k • lastEval a R + (firstEval a S - lastEval a S) := by
    unfold w k
    rw [he,smul_add,smul_smul,inv_smul_smul₀ hd]
  have hi : LinearIndependent ℂ ![lastEval a R,w] := by
    apply pair_of_outside H.end_ne
    intro hh
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp hh
    rw [hw'] at hb
    exact pairLI_smul H.independent (r := b-k) (by rw [sub_smul,hb,add_sub_cancel_left])
  obtain ⟨E,ea,ex,ey⟩ := axes_with_a hi H.clear' ((ev_comm _ _).trans (ray_ev_zero hr hz)) H.unit
  refine ⟨w,E,_,_,ea,hr,only_rescale A hw hr,table_change H.table hw hr k,by rw [ea,H.clear],
    by rw [ea,ey,map_sub,map_smul,H.clear,smul_zero,sub_zero],by rw [ea]; exact hb,Or.inl ?_⟩
  rw [ea,ex,ey,map_sub,map_smul]
  exact ⟨rfl,by rw [hw']; abel⟩

end
end G10
end QR3
end PU2
