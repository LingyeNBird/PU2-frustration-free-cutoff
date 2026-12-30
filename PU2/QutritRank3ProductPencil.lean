module

public import PU2.QutritRank3MovingPlanes

@[expose] public section


/-!
# The binary pencil belonging to a product relation

Let a ⊗ b be a nonzero relation. Every nonzero v in ker b has a
predecessor. Suppose its predecessor is always unique up to scale.
For independent v,w in that plane, the pairs of contractions of all
relations on v,w form a two-dimensional space. Every nonzero element
consists of two independent vectors. The two projections therefore
cannot have the same range, by the eigenvalue argument for RowFree.
In particular distinct targets have distinct predecessors.

Only uniqueness on ker b is used here. This matters in the square
stratum, where branches outside that plane are allowed.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

variable {a b c d : V} {J K : Pair}

lemma factor_iff : tensorVecQ a b ∈ rowSpaceQ h ↔ Vanishes h a b := by
  rw [qutrit_row_iff_annihilates]
  simp only [Vanishes,← QSkew.val₂_sum,QSkew.val₂,ev_swap_pair]

/-- A product relation with nonzero factors in a finite rank-three system. -/
structure Factor (h : TwoQuditOp 3) (a b : V) : Prop where
  finite : FinCase h
  left : a ≠ 0
  right : b ≠ 0
  row : tensorVecQ a b ∈ rowSpaceQ h

def SimpleIn (h : TwoQuditOp 3) (b : V) : Prop :=
  ∀ v : V, v ≠ 0 → ev b v = 0 → Module.finrank ℂ (pred h v) ≤ 1

def SimpleOut (h : TwoQuditOp 3) (a : V) : Prop :=
  ∀ u : V, u ≠ 0 → ev a u = 0 → Module.finrank ℂ (succ h u) ≤ 1

lemma simpleIn_rev : SimpleIn (revOp h) b ↔ SimpleOut h b := by
  unfold SimpleIn SimpleOut
  rw [show pred (revOp h) = succ h from funext (pred_rev h)]

lemma simpleOut_rev : SimpleOut (revOp h) b ↔ SimpleIn h b := by
  unfold SimpleIn SimpleOut
  rw [show succ (revOp h) = pred h from funext (succ_rev h)]

lemma simple_of_no_pred (hp : NoPred h) (b : V) : SimpleIn h b := fun v hv _ => hp v hv

lemma simple_of_no_succ (hs : NoSucc h) (a : V) : SimpleOut h a := fun u hu _ => hs u hu

lemma no_pred_iff (h : TwoQuditOp 3) : NoPred h ↔ ∀ b, SimpleIn h b :=
  ⟨simple_of_no_pred,fun ht v hv => ht 0 v hv (by simp [ev_apply])⟩

lemma pred_terminal_iff (h : TwoQuditOp 3) (v : V) : ¬ HasPred h v ↔ pred h v = ⊥ := by
  rw [← hasSucc_rev,terminal_iff,succ_rev]

lemma FinCase.pred_iff (F : FinCase h) :
    HasPred h v ↔ ∃ J ∈ rowSpaceQ h, J ≠ 0 ∧ lastEval v J = 0 := by
  have hne : HasPred h v ↔ LinearMap.ker (incoming h v) ≠ ⊥ := by
    rw [← Submodule.one_le_finrank_iff,F.in_rank,Submodule.one_le_finrank_iff,
      Ne,← pred_terminal_iff,not_not]
  rw [hne]
  constructor
  · intro ht
    obtain ⟨J,hJ,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ht
    exact ⟨J.val,J.property,fun he => hn (Subtype.ext he),
      (incoming_eq _ _ _).symm.trans (LinearMap.mem_ker.mp hJ)⟩
  · rintro ⟨J,hJ,hn,he⟩ h0
    have hh : (⟨J,hJ⟩ : rowSpaceQ h) ∈ LinearMap.ker (incoming h v) :=
      LinearMap.mem_ker.mpr ((incoming_eq _ _ _).trans he)
    rw [h0,Submodule.mem_bot] at hh
    exact hn (congrArg Subtype.val hh)

lemma FinCase.succ_iff (F : FinCase h) : HasSucc h u ↔ ∃ J, Incident h u J := by
  refine ⟨F.incident,?_⟩
  rintro ⟨J,H⟩
  by_contra hn
  exact H.nz (congrArg Subtype.val (F.out_inj hn (a₁ := ⟨J,H.mem⟩) (a₂ := 0)
    (H.kill.trans (map_zero _).symm)))

lemma two_incoming (F : FinCase h) (hl : Module.finrank ℂ (pred h v) ≤ 1)
    (hJ : J ∈ rowSpaceQ h) (hn : J ≠ 0) (he : lastEval v J = 0)
    (hK : K ∈ rowSpaceQ h) (he' : lastEval v K = 0) : ∃ c : ℂ, c • J = K := by
  let j : rowSpaceQ h := ⟨J,hJ⟩
  let k : rowSpaceQ h := ⟨K,hK⟩
  have hj : j ∈ LinearMap.ker (incoming h v) :=
    LinearMap.mem_ker.mpr ((incoming_eq _ _ _).trans he)
  have hk : k ∈ LinearMap.ker (incoming h v) :=
    LinearMap.mem_ker.mpr ((incoming_eq _ _ _).trans he')
  have hj' : j ≠ 0 := fun h₀ => hn (congrArg Subtype.val h₀)
  rw [line_rank ((F.in_rank v).le.trans hl) hj' hj] at hk
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hk
  exact ⟨c,congrArg Subtype.val hc⟩

def cols (M : Pair) : V →ₗ[ℂ] V := rows (flipPair M)

lemma cols_apply (M : Pair) (v : V) : cols M v = lastEval v M := first_flip _ _

def doubleIn (h : TwoQuditOp 3) (v w : V) : rowSpaceQ h →ₗ[ℂ] V × V :=
  (incoming h v).prod (incoming h w)

lemma doubleIn_apply (h : TwoQuditOp 3) (v w : V) (M : rowSpaceQ h) :
    doubleIn h v w M = (lastEval v M.val,lastEval w M.val) := by
  exact Prod.ext (incoming_eq _ _ _) (incoming_eq _ _ _)

namespace Factor

lemma reverse (H : Factor h a b) : Factor (revOp h) b a :=
  ⟨H.finite.reverse,H.right,H.left,factor_iff.mpr (factor_iff.mp H.row).reverse⟩

lemma nz (H : Factor h a b) : tensorVecQ a b ≠ 0 := tensor_ne_zero H.left H.right

lemma vanish (H : Factor h a b) : Vanishes h a b := factor_iff.mp H.row

lemma edge (H : Factor h a b) (he : tensorVecQ u v ∈ opKerQ h) : ev a u = 0 ∨ ev b v = 0 :=
  mul_eq_zero.mp ((product_eval a b u v).symm.trans
    ((mem_opKerQ_iff_forall_rowSpaceQ _ _).mp he _ H.row))

lemma last (_H : Factor h a b) (hv : ev b v = 0) : lastEval v (tensorVecQ a b) = 0 := by
  rw [lastEval_tensor,ev_comm,hv,zero_smul]

lemma pred (H : Factor h a b) (hv : ev b v = 0) : HasPred h v :=
  H.finite.pred_iff.mpr ⟨_,H.row,H.nz,H.last hv⟩

lemma source (H : Factor h a b) (hu : ev a u = 0) : HasSucc h u :=
  (hasPred_rev h u).mp (H.reverse.pred hu)

lemma unique_row (H : Factor h a b) (hp : SimpleIn h b) (hv : v ≠ 0) (hv' : ev b v = 0)
    (hJ : J ∈ rowSpaceQ h) (he : lastEval v J = 0) : ∃ c : ℂ, c • tensorVecQ a b = J :=
  two_incoming H.finite (hp v hv hv') H.row H.nz (H.last hv') hJ he

lemma unique_product (H : Factor h a b) (hp : SimpleIn h b) (H' : Factor h c d) :
    ray a = ray c ∧ ray b = ray d := by
  obtain ⟨v,hv,hv₁,hv₂⟩ := plane_intersection (plane_dim H.right).ge (plane_dim H'.right).ge
  obtain ⟨t,he⟩ := H.unique_row hp hv (LinearMap.mem_ker.mp hv₁) H'.row
    (H'.last (LinearMap.mem_ker.mp hv₂))
  have ha : c ∈ ray a := by
    obtain ⟨x,hx⟩ := ev_surjective H'.right 1
    have ht := congrArg (lastEval x) he
    rw [map_smul,lastEval_tensor,lastEval_tensor,ev_comm x d,hx,one_smul,smul_smul] at ht
    exact Submodule.mem_span_singleton.mpr ⟨_,ht⟩
  have hb : d ∈ ray b := by
    obtain ⟨x,hx⟩ := ev_surjective H'.left 1
    have ht := congrArg (firstEval x) he
    rw [map_smul,firstEval_tensor,firstEval_tensor,ev_comm x c,hx,one_smul,smul_smul] at ht
    exact Submodule.mem_span_singleton.mpr ⟨_,ht⟩
  exact ⟨(ray_of_mem H'.left ha).symm,(ray_of_mem H'.right hb).symm⟩

lemma linear_cols (H : Factor h a b) (hp : SimpleIn h b)
    (hv : ev b v = 0) (hw : ev b w = 0) (hi : LinearIndependent ℂ ![v,w])
    (hJ : J ∈ rowSpaceQ h) (hne : ¬ ∃ c : ℂ, c • tensorVecQ a b = J) :
    LinearIndependent ℂ ![lastEval v J,lastEval w J] := by
  apply LinearIndependent.pair_iff.mpr
  intro r s he
  apply LinearIndependent.pair_iff.mp hi
  by_contra hn
  apply hne
  apply H.unique_row hp hn (by rw [map_add,map_smul,map_smul,hv,hw,smul_zero,smul_zero,add_zero]) hJ
  rw [← cols_apply,map_add,map_smul,map_smul,cols_apply,cols_apply]
  exact he


lemma free (H : Factor h a b) (hp : SimpleIn h b)
    (hv : ev b v = 0) (hw : ev b w = 0) (hi : LinearIndependent ℂ ![v,w]) :
    RowFree (LinearMap.range (doubleIn h v w)) := by
  rintro _ ⟨M,rfl⟩ hn
  rw [doubleIn_apply] at hn ⊢
  apply H.linear_cols hp hv hw hi M.property
  rintro ⟨c,hc⟩
  exact hn (by rw [← hc,map_smul,map_smul,H.last hv,H.last hw,smul_zero]; rfl)

lemma double_rank (H : Factor h a b) (hp : SimpleIn h b) (hv : ev b v = 0)
    (hw : ev b w = 0) (hi : LinearIndependent ℂ ![v,w]) :
    Module.finrank ℂ (LinearMap.range (doubleIn h v w)) = 2 := by
  apply (H.free hp hv hw hi).rank_two
  have hl : LinearMap.ker (doubleIn h v w) ≤ LinearMap.ker (incoming h v) := by
    intro M hm
    exact LinearMap.mem_ker.mpr (congrArg Prod.fst (LinearMap.mem_ker.mp hm))
  have hu := (Submodule.finrank_mono hl).trans ((H.finite.in_rank v).le.trans
    (hp v (pairLI_left_ne hi) hv))
  have he := LinearMap.finrank_range_add_finrank_ker (doubleIn h v w)
  rw [H.finite.rank] at he
  omega

lemma no_common_pred (H : Factor h a b) (hp : SimpleIn h b)
    (hv : ev b v = 0) (hw : ev b w = 0) (hi : LinearIndependent ℂ ![v,w])
    (hu : u ≠ 0) (hv' : tensorVecQ u v ∈ opKerQ h) (hw' : tensorVecQ u w ∈ opKerQ h) :
    False := by
  let S := LinearMap.range (doubleIn h v w)
  have hr : Module.finrank ℂ S = 2 := H.double_rank hp hv hw hi
  have hf : RowFree S := H.free hp hv hw hi
  have hl : LinearMap.range (RowFree.left S) = LinearMap.ker (ev u) := by
    apply Submodule.eq_of_le_of_finrank_eq _ ((hf.left_rank hr.ge).trans (plane_dim hu).symm)
    rintro _ ⟨⟨_,M,rfl⟩,rfl⟩
    exact LinearMap.mem_ker.mpr ((edge_in _ _ _).mp hv' M)
  apply hf.not_same (by omega)
  rw [hl]
  rintro _ ⟨⟨_,M,rfl⟩,rfl⟩
  exact LinearMap.mem_ker.mpr ((edge_in _ _ _).mp hw' M)

lemma independent_pred (H : Factor h a b) (hp : SimpleIn h b)
    (hv : ev b v = 0) (hw : ev b w = 0) (hi : LinearIndependent ℂ ![v,w])
    (hx : x ≠ 0) (hy : y ≠ 0) (he : tensorVecQ x v ∈ opKerQ h)
    (hf : tensorVecQ y w ∈ opKerQ h) : LinearIndependent ℂ ![x,y] :=
  li_of_ne_ray hx hy (fun hr => H.no_common_pred hp hv hw hi hy (ray_edge he hr rfl) hf)

lemma equation (_H : Factor h a b) (hp : SimpleIn h b) (hv : v ≠ 0)
    (hv' : ev b v = 0) (hx : x ≠ 0) (he : tensorVecQ x v ∈ opKerQ h)
    (hz : ev z x = 0) : ∃ J ∈ rowSpaceQ h, lastEval v J = z := by
  have hm : z ∈ LinearMap.range (incoming h v) := by
    rw [incoming_range,mem_perp,line_rank (hp v hv hv') hx he]
    rintro _ hu
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [map_smul,hz,smul_zero]
  obtain ⟨M,hM⟩ := hm
  exact ⟨_,M.property,(incoming_eq _ _ _).symm.trans hM⟩

lemma two_imply_all (hv : ev b v = 0) (hw : ev b w = 0)
    (hi : LinearIndependent ℂ ![v,w]) (hb : b ≠ 0) (hu : ev b u = 0)
    (h₁ : ev x (lastEval v J) = 0) (h₂ : ev x (lastEval w J) = 0) :
    ev x (lastEval u J) = 0 := by
  obtain ⟨c,d,rfl⟩ := mix_of_mem hi (plane_dim hb) (LinearMap.mem_ker.mpr hv)
    (LinearMap.mem_ker.mpr hw) (LinearMap.mem_ker.mpr hu)
  rw [← cols_apply,map_add,map_smul,map_smul,cols_apply,cols_apply,map_add,map_smul,map_smul,
    h₁,h₂,smul_zero,smul_zero,zero_add]

/-- Three distinct binary target directions cannot have predecessors
in any one plane. This is the incidence form of conic nondegeneracy. -/
lemma three_pred (H : Factor h a b) (hp : SimpleIn h b)
    (hu : ev b u = 0) (hv : ev b v = 0) (hw : ev b w = 0)
    (iuv : LinearIndependent ℂ ![u,v]) (iuw : LinearIndependent ℂ ![u,w])
    (ivw : LinearIndependent ℂ ![v,w]) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (ex : tensorVecQ x u ∈ opKerQ h) (ey : tensorVecQ y v ∈ opKerQ h)
    (ez : tensorVecQ z w ∈ opKerQ h) (ht : t ≠ 0)
    (tx : ev t x = 0) (ty : ev t y = 0) (tz : ev t z = 0) : False := by
  obtain ⟨J,hJ,hJu⟩ := H.equation hp (pairLI_left_ne iuv) hu hx ex tx
  have hn : ¬ ∃ c : ℂ, c • tensorVecQ a b = J := by
    rintro ⟨c,rfl⟩
    exact ht (by rw [← hJu,map_smul,H.last hu,smul_zero])
  have hi := H.linear_cols hp hu hv iuv hJ hn
  have h₁ : ev y (lastEval v J) = 0 := by
    have hh := (edge_in _ _ _).mp ey ⟨J,hJ⟩
    rw [incoming_eq] at hh
    exact hh
  have h₂ : ev z (lastEval w J) = 0 := by
    have hh := (edge_in _ _ _).mp ez ⟨J,hJ⟩
    rw [incoming_eq] at hh
    exact hh
  have h₃ : ev z (lastEval v J) = 0 :=
    two_imply_all hu hw iuw H.right hv (by rw [hJu,ev_comm,tz]) h₂
  have hm : z ∈ ray y := two_cuts_line hy (by rw [hJu,ty]) ((ev_comm _ _).trans h₁)
    hi (by rw [hJu,tz]) ((ev_comm _ _).trans h₃)
  exact ne_ray_of_li (H.independent_pred hp hv hw ivw hy hz ey ez) (ray_of_mem hz hm).symm

end Factor
end
end QR3
end PU2
