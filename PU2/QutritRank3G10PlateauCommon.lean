module

public import PU2.QutritRank3G10PlateauInsertion

@[expose] public section


/-!
# The common-kernel obstruction on the square stratum

Use the three coefficients of the alternating part of a relation.
The square lies in their kernel. Nonzero alternating parts of
relations killing a point on both sides therefore put the point
on a fixed line. Two other common points outside the binary line
would force all relations symmetric and give a two-cycle.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module

variable {p q r : V} {J K : Pair}

def Common (h : TwoQuditOp 3) (v : V) : Prop := ∃ J, Incident h v J ∧ lastEval v J = 0

lemma Common.reverse (H : Common h v) : Common (revOp h) v := by
  obtain ⟨J,hJ,hL⟩ := H
  exact ⟨flipPair J,⟨(flip_relation _ _).mpr hJ.mem,fun he =>
    hJ.nz ((flip_flip J).symm.trans ((congrArg flipPair he).trans (map_zero _))),hL⟩,hJ.kill⟩

lemma Insertion.common (H : Insertion h n p) (A : FinCase h) (hm : Mid h p) :
    Common h p := by
  obtain ⟨hn,U,B,d,hu,ha,hd,he⟩ := H
  obtain ⟨s,hs⟩ := test_one hn
  obtain ⟨e,hk,_⟩ := local_step hu ha hs he
  obtain ⟨J,hJ,hj,hl⟩ := A.pred_iff.mp hm.2
  obtain ⟨q,hq,hpq⟩ := hm.1
  refine ⟨J,⟨hJ,hj,?_⟩,hl⟩
  have hp : ev (firstEval p J) p = 0 := by
    rw [ev_comm,← Table.dot_first,Table.dot_last,hl,map_zero]
  have hh : ev (firstEval p J) q = 0 := by
    rw [ev_comm,← Table.dot_first]
    exact (mem_opKerQ_iff_forall_rowSpaceQ _ _).mp hpq _ hJ
  have ht := (mem_opKerQ_iff_forall_rowSpaceQ _ _).mp hk J hJ
  rw [dotProduct_add,Table.dot_first,Table.dot_last J e,hl,map_zero,add_zero,ev_comm] at ht
  by_contra he'
  have hi := li_of_ne_ray hn hq ((earlier_edge hq hpq).different A hn)
  obtain ⟨a,b,rfl⟩ := mix_of_mem hi (plane_dim he')
    (LinearMap.mem_ker.mpr hp) (LinearMap.mem_ker.mpr hh) (LinearMap.mem_ker.mpr ht)
  exact hd (Submodule.mem_sup.mpr ⟨_,(ray p).smul_mem a (ray_mem p),
    _,(succ h p).smul_mem b hpq,rfl⟩)

def altVec : Pair →ₗ[ℂ] V where
  toFun M := ![M (1,2)-M (2,1),M (2,0)-M (0,2),M (0,1)-M (1,0)]
  map_add' M N := by funext i; fin_cases i <;> simp <;> ring
  map_smul' a M := by funext i; fin_cases i <;> simp <;> ring

lemma alt_square (z : V) : altVec (tensorVecQ z z) = 0 := by
  funext i
  fin_cases i <;> simp [altVec,tensorVecQ] <;> ring

lemma alt_identity (J : Pair) (p : V) :
    normal p (altVec J) = lastEval p J - firstEval p J := by
  funext i
  fin_cases i <;> simp [normal,altVec,firstEval,lastEval,Fin.sum_univ_three] <;> ring

lemma alt_zero (ha : altVec J = 0) (p : V) : lastEval p J = firstEval p J := by
  rw [← sub_eq_zero,← alt_identity,ha]
  funext i
  fin_cases i <;> simp [normal]

lemma common_line (A : Square h z) :
    ∃ t, t ≠ 0 ∧ ∀ p, p ≠ 0 → ∀ J, Incident h p J → lastEval p J = 0 →
      altVec J ≠ 0 → ev t p = 0 := by
  obtain ⟨R,S,T⟩ := A.table
  obtain ⟨t,ht,hr,hs⟩ := common_zero (altVec R) (altVec S)
  refine ⟨t,ht,?_⟩
  intro p hp J hJ hl hn
  have he : ray (altVec J) = ray p := by
    symm
    by_contra hh
    exact normal_ne (li_of_ne_ray hp hn hh) (by rw [alt_identity,hl,hJ.kill,sub_self])
  obtain ⟨c,hc⟩ := scalar_of_ray he
  rw [← hc,map_smul]
  obtain ⟨a,b,d,hj⟩ := T.complete hJ.mem
  simp only [hj,map_add,map_smul,alt_square,smul_zero,zero_add,
    (ev_comm t (altVec R)).trans hr,(ev_comm t (altVec S)).trans hs]

lemma common_nonproduct (A : Square h z) (hp : NoPred h) (H : Incident h p J)
    (hz : ev z p ≠ 0) : Nonproduct J := by
  rintro ⟨a,b,rfl⟩
  have ha : a ≠ 0 := fun he => H.nz (by rw [he,tensor_zero_l])
  have hb : b ≠ 0 := fun he => H.nz (by rw [he,tensor_zero_r])
  have hr := (A.factor.unique_product (simple_of_no_pred hp z) ⟨A.base,ha,hb,H.mem⟩).1
  obtain ⟨c,hc⟩ := scalar_of_ray hr.symm
  have h₀ := H.kill
  rw [firstEval_tensor,smul_eq_zero] at h₀
  exact hz (by rw [← hc,ev_comm,map_smul,h₀.resolve_right hb,smul_zero])


lemma common_table (A : Square h z) (hp : NoPred h) (H : Incident h p J)
    (G : Incident h q K) (hl : lastEval q K = 0) (hp' : ev z p ≠ 0)
    (hq' : ev z q ≠ 0) (hn : p ≠ 0) (hn' : q ≠ 0) (he : ray p ≠ ray q) :
    Table h z J K := by
  refine ⟨A,H.mem,G.mem,?_⟩
  intro a b c hh
  have ht := congrArg (fun M => M ⬝ᵥ tensorVecQ p q) hh
  simp only [add_dotProduct,smul_dotProduct,product_eval,Table.dot_first J,Table.dot_last K,
    H.kill,hl,map_zero,mul_zero,add_zero,zero_dotProduct,smul_eq_mul] at ht
  have ha := (mul_eq_zero.mp ht).resolve_right (mul_ne_zero hp' hq')
  rw [ha,zero_smul,zero_add] at hh
  have hc : c = 0 := by
    by_contra hc
    apply he
    apply H.left_unique hn (common_nonproduct A hp H hp') hn'
    have hv := congrArg (firstEval q) hh
    rw [map_add,map_smul,map_smul,G.kill,smul_zero,add_zero,map_zero] at hv
    have hb : b ≠ 0 := fun hb => G.nz ((smul_eq_zero.mp
      (show c • K = 0 by rwa [hb,zero_smul,zero_add] at hh)).resolve_left hc)
    exact (smul_eq_zero.mp hv).resolve_left hb
  rw [hc,zero_smul,add_zero] at hh
  exact ⟨ha,(smul_eq_zero.mp hh).resolve_right H.nz,hc⟩

lemma symmetric_one (A : Square h z) (hp : NoPred h) :
    Bound (fun p => ev z p ≠ 0 ∧ ∃ J, Incident h p J ∧ lastEval p J = 0 ∧ altVec J = 0) 1 := by
  apply Bound.single
  rintro p q hn hn' ⟨hz,J,H,_,hj⟩ ⟨hz',K,G,hl,hk⟩
  by_contra he
  have T := common_table A hp H G hl hz hz' hn hn' he
  obtain ⟨r,hr,hpr⟩ := A.base.succ_iff.mpr ⟨J,H⟩
  apply no_two_cycle A.base.finite hn hr hpr
  rw [T.pair,product_eval,Table.dot_last J,Table.dot_last K,alt_zero hj,alt_zero hk,H.kill,
    map_zero,mul_comm]
  rw [T.pair,product_eval,Table.dot_first J,Table.dot_first K] at hpr
  exact ⟨hpr.1,rfl,hpr.2.2⟩

/-- At most three common-kernel points away from the binary line. -/
theorem common_off (A : Square h z) (hp : NoPred h) :
    Bound (fun p => Common h p ∧ ev z p ≠ 0) 3 := by
  obtain ⟨t,ht,he⟩ := common_line A
  obtain ⟨q,hq,hm⟩ := A.source_conic (simple_of_no_pred hp z)
  apply ((hq.2.2 t ht).union (symmetric_one A hp)).mono
  rintro p hn ⟨⟨J,H,hl⟩,hz⟩
  by_cases ha : altVec J = 0
  · exact Or.inr ⟨hz,J,H,hl,ha⟩
  exact Or.inl ⟨((hm p).mp (A.base.succ_iff.mpr ⟨J,H⟩)).resolve_left hz,he p hn J H hl ha⟩

end
end G10
end QR3
end PU2
