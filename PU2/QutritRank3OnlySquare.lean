module

public import PU2.QutritRank3ProductCuts

@[expose] public section


/-!
# When the square is the only product

Let a have a successor plane and b a predecessor plane, with a,b
both binary. Take two rows other than zz, killing a on the left and
b on the right respectively. They are independent modulo zz.
Indeed a row satisfying both vanishing conditions is either silent
on binary squares or becomes a nonzero extra product after subtracting
a multiple of zz. The first case gives just the square line.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

variable {a b : V} {M N R S : Pair}

lemma Square.binary_branches (A : Square h z) (hs : ¬ SimpleOut h z) (hp : ¬ SimpleIn h z) :
    ∃ P : BranchPair h, ev P.a z = 0 ∧ ev P.b z = 0 := by
  simp only [SimpleOut,SimpleIn,not_forall,not_le] at hs hp
  obtain ⟨a,ha,hz,hh⟩ := hs
  obtain ⟨b,hb,ht,hk⟩ := hp
  exact ⟨⟨a,b,ha,hb,le_antisymm (succ_lt_top A.base.finite ha) hh,
    le_antisymm (pred_lt_top A.base.finite hb) hk⟩,(ev_comm _ _).trans hz,(ev_comm _ _).trans ht⟩

lemma Square.second_left (A : Square h z) (_ha : ev a z = 0)
    (hs : 2 ≤ Module.finrank ℂ (succ h a)) :
    ∃ M ∈ rowSpaceQ h, firstEval a M = 0 ∧ ¬ ∃ c : ℂ, c • tensorVecQ z z = M := by
  have hr := hs.trans_eq (A.base.dual_restriction a).symm
  obtain ⟨M,hm,hi⟩ := second_of_two hr A.factor.nz
  rw [pencil_eq_first,opKerQ_koszulDualOp,Submodule.mem_inf,LinearMap.mem_ker] at hm
  refine ⟨M,hm.1,hm.2,?_⟩
  rintro ⟨c,hc⟩
  have he : c • tensorVecQ z z + (-1 : ℂ) • M = 0 := by rw [hc,neg_one_smul,add_neg_cancel]
  exact (by norm_num : (-1 : ℂ) ≠ 0) (LinearIndependent.pair_iff.mp hi _ _ he).2

lemma Square.second_right (A : Square h z) (hb : ev b z = 0)
    (hp : 2 ≤ Module.finrank ℂ (pred h b)) :
    ∃ M ∈ rowSpaceQ h, lastEval b M = 0 ∧ ¬ ∃ c : ℂ, c • tensorVecQ z z = M := by
  rw [← succ_rev] at hp
  obtain ⟨M,hm,h₀,h₁⟩ := A.reverse.second_left hb hp
  refine ⟨flipPair M,(flip_relation _ _).mp hm,(last_flip _ _).trans h₀,?_⟩
  rintro ⟨c,hc⟩
  have hh := congrArg flipPair hc
  rw [map_smul,flip_tensor,QBranch.flip_flip] at hh
  exact h₁ ⟨c,hh⟩

/-- Vanishing on two first and two last directions determines a
multiple of the square. No row-space membership is required. -/
lemma four_zeros (hz : z ≠ 0) (ha : ev a z = 0) (hb : ev b z = 0)
    (hi : LinearIndependent ℂ ![a,b])
    (fa : firstEval a M = 0) (fb : firstEval b M = 0)
    (la : lastEval a M = 0) (lb : lastEval b M = 0) :
    ∃ c : ℂ, c • tensorVecQ z z = M := by
  obtain ⟨u,hu⟩ := row_direction (M := M) (v := z) (fun i =>
    two_cuts_line hz ha hb hi (congrFun la i) (congrFun lb i))
  rw [hu,firstEval_tensor] at fa fb
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    (two_cuts_line hz ha hb hi ((smul_eq_zero.mp fa).resolve_right hz)
      ((smul_eq_zero.mp fb).resolve_right hz))
  exact ⟨c,by rw [hu,← tensor_scale_left,hc]⟩

structure OnlySquare (h : TwoQuditOp 3) (z : V) : Prop where
  sq : Square h z
  only : ¬ Extra h z

namespace OnlySquare

lemma left_line (H : OnlySquare h z) (hx : x ≠ 0) (hy : y ≠ 0)
    (hr : tensorVecQ x y ∈ rowSpaceQ h) : ray x = ray z := by
  by_contra hd
  exact H.only ⟨x,y,⟨H.sq.base,hx,hy,hr⟩,hd⟩

lemma right_line (H : OnlySquare h z) (hx : x ≠ 0) (hy : y ≠ 0)
    (hr : tensorVecQ x y ∈ rowSpaceQ h) : ray y = ray z := by
  have he := row_ray hr (H.left_line hx hy hr) rfl
  exact ray_of_mem hy (H.sq.base.same_left H.sq.nz H.sq.nz H.sq.row he)

lemma left_test (H : OnlySquare h z) (hu : ev u z = 0) (he : ev u x ≠ 0)
    (hr : tensorVecQ x y ∈ rowSpaceQ h) : y = 0 := by
  by_contra hy
  have hx : x ≠ 0 := fun hh => he (by rw [hh,map_zero])
  exact he (LinearMap.mem_ker.mp (ray_transfer (S := LinearMap.ker (ev u))
    (H.left_line hx hy hr).symm (LinearMap.mem_ker.mpr hu)))

lemma right_test (H : OnlySquare h z) (hu : ev u z = 0) (he : ev u y ≠ 0)
    (hr : tensorVecQ x y ∈ rowSpaceQ h) : x = 0 := by
  by_contra hx
  have hy : y ≠ 0 := fun hh => he (by rw [hh,map_zero])
  exact he (LinearMap.mem_ker.mp (ray_transfer (S := LinearMap.ker (ev u))
    (H.right_line hx hy hr).symm (LinearMap.mem_ker.mpr hu)))


theorem both_zero (H : OnlySquare h z) (ha : ev a z = 0) (hb : ev b z = 0)
    (hi : LinearIndependent ℂ ![a,b]) (hm : M ∈ rowSpaceQ h)
    (fa : firstEval a M = 0) (lb : lastEval b M = 0) :
    ∃ c : ℂ, c • tensorVecQ z z = M := by
  have hab : ev a (lastEval a M) = 0 := by rw [ev_swap_pair,fa,map_zero]
  have hbb : ev b (firstEval b M) = 0 := by rw [← ev_swap_pair,lb,map_zero]
  by_cases hz : ev a (firstEval b M) = 0
  · apply H.sq.base.proportional H.sq.nz (silent_left H.sq.row) H.sq.factor.nz
    refine ⟨hm,?_⟩
    intro u hu
    obtain ⟨r,s,rfl⟩ := mix_of_mem hi H.sq.rank (mem_binary.mpr ((ev_comm _ _).trans ha))
      (mem_binary.mpr ((ev_comm _ _).trans hb)) (mem_binary.mpr hu)
    rw [Table.dot_first,← rows_apply,map_add,map_smul,map_smul,rows_apply,rows_apply,fa,
      smul_zero,zero_add,map_smul,ev_comm]
    rw [map_add,map_smul,map_smul,ev_comm _ a,ev_comm _ b,hz,hbb,smul_zero,smul_zero,
      add_zero,smul_zero]
  let r := ev a (firstEval b M)
  let x := r⁻¹ • lastEval a M
  let y := firstEval b M
  have hax : ev a x = 0 := by simp only [x,map_smul,hab,smul_zero]
  have hbx : ev b x = 1 := by
    rw [show x = r⁻¹ • lastEval a M from rfl,map_smul,ev_swap_pair,smul_eq_mul]
    exact inv_mul_cancel₀ hz
  have f₁ : firstEval a (M-tensorVecQ x y) = 0 := by
    rw [map_sub,fa,firstEval_tensor,hax,zero_smul,sub_zero]
  have f₂ : firstEval b (M-tensorVecQ x y) = 0 := by
    rw [map_sub,firstEval_tensor,hbx,one_smul,sub_eq_zero]
  have l₁ : lastEval a (M-tensorVecQ x y) = 0 := by
    rw [map_sub,lastEval_tensor,sub_eq_zero]
    exact (smul_inv_smul₀ hz (lastEval a M)).symm
  have l₂ : lastEval b (M-tensorVecQ x y) = 0 := by
    rw [map_sub,lb,lastEval_tensor,show ev b y = 0 from hbb,zero_smul,sub_zero]
  obtain ⟨c,hc⟩ := four_zeros H.sq.nz ha hb hi f₁ f₂ l₁ l₂
  have hr : tensorVecQ x y ∈ rowSpaceQ h := by
    rw [show tensorVecQ x y = M-c • tensorVecQ z z by rw [hc,sub_sub_cancel]]
    exact Submodule.sub_mem _ hm (Submodule.smul_mem _ _ H.sq.row)
  exact (hz (by rw [show firstEval b M = 0 from H.left_test hb (hbx.trans_ne one_ne_zero) hr,
    map_zero])).elim

theorem choose (H : OnlySquare h z) (P : BranchPair h) (ha : ev P.a z = 0) (hb : ev P.b z = 0) :
    ∃ R S, Table h z R S ∧ firstEval P.a R = 0 ∧ lastEval P.b S = 0 := by
  have hi := pairLI_flip (pair_of_outside P.hb (P.not_proportional H.sq.base.finite))
  obtain ⟨R,hr,fr,hn⟩ := H.sq.second_left ha P.out_dim.ge
  obtain ⟨S,hs,ls,ht⟩ := H.sq.second_right hb P.in_dim.ge
  have hl : lastEval P.b R ≠ 0 := fun he => hn (H.both_zero ha hb hi hr fr he)
  have hf : firstEval P.a S ≠ 0 := fun he => ht (H.both_zero ha hb hi hs he ls)
  refine ⟨R,S,⟨H.sq,hr,hs,?_⟩,fr,ls⟩
  intro i j k he
  have hj := congrArg (lastEval P.b) he
  rw [map_add,map_add,map_smul,map_smul,map_smul,lastEval_tensor,hb,zero_smul,smul_zero,
    zero_add,ls,smul_zero,add_zero,map_zero] at hj
  have hk := congrArg (firstEval P.a) he
  rw [map_add,map_add,map_smul,map_smul,map_smul,firstEval_tensor,ha,zero_smul,smul_zero,
    zero_add,fr,smul_zero,zero_add,map_zero] at hk
  have h₁ := (smul_eq_zero.mp hj).resolve_right hl
  have h₂ := (smul_eq_zero.mp hk).resolve_right hf
  rw [h₁,h₂,zero_smul,zero_smul,add_zero,add_zero] at he
  exact ⟨(smul_eq_zero.mp he).resolve_right H.sq.factor.nz,h₁,h₂⟩

lemma scale (T : Table h z R S) {r s : ℂ} (hr : r ≠ 0) (hs : s ≠ 0) :
    Table h z (r • R) (s • S) := by
  refine ⟨T.sq,Submodule.smul_mem _ _ T.fst,Submodule.smul_mem _ _ T.snd,?_⟩
  intro a b c he
  rw [smul_smul,smul_smul] at he
  obtain ⟨ha,hb,hc⟩ := T.cancel _ _ _ he
  exact ⟨ha,(mul_eq_zero.mp hb).resolve_right hr,(mul_eq_zero.mp hc).resolve_right hs⟩

lemma adapt (H : OnlySquare h z) (P : BranchPair h) (ha : ev P.a z = 0) (hb : ev P.b z = 0) :
    ∃ R S, Table h z R S ∧ firstEval P.a R = 0 ∧ lastEval P.b S = 0 ∧
      ev P.b (lastEval P.b R) = 1 ∧ ev P.a (firstEval P.a S) = 1 := by
  obtain ⟨R,S,T,hr,hs⟩ := H.choose P ha hb
  have h₁ : ev P.b (lastEval P.b R) ≠ 0 := by
    intro he
    apply no_loop H.sq.base.finite P.hb
    rw [T.edge',ev_comm z P.b,hb,zero_mul,he,hs,map_zero]
    exact ⟨rfl,rfl,rfl⟩
  have h₂ : ev P.a (firstEval P.a S) ≠ 0 := by
    intro he
    apply no_loop H.sq.base.finite P.ha
    rw [T.edge,ev_comm z P.a,ha,zero_mul,hr,map_zero,he]
    exact ⟨rfl,rfl,rfl⟩
  refine ⟨_,_,scale T (inv_ne_zero h₁) (inv_ne_zero h₂),?_,?_,?_,?_⟩
  · rw [map_smul,hr,smul_zero]
  · rw [map_smul,hs,smul_zero]
  · rw [map_smul,map_smul,smul_eq_mul,inv_mul_cancel₀ h₁]
  · rw [map_smul,map_smul,smul_eq_mul,inv_mul_cancel₀ h₂]

end OnlySquare

end
end QR3
end PU2
