module

public import PU2.QutritRank3TheoremM

@[expose] public section


/-!
# Three equations with one square

A table consists of zz and two further equations R,S, with the
ordinary bilinear pairing on the physical kernel. We record both
directions of the membership criterion and the change under reversal.
At a binary point with only one successor the two evaluations are
independent. At a point without binary predecessors the two remaining
equations can be assigned arbitrary values by a binary first letter.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

variable {R S J : Pair}

lemma flip_relation (h : TwoQuditOp 3) (J : Pair) :
    J ∈ rowSpaceQ (revOp h) ↔ flipPair J ∈ rowSpaceQ h := by
  rw [← opKerQ_koszulDualOp,opKerQ_koszulDualOp_revOp,flip_mem,opKerQ_koszulDualOp]

lemma Square.factor (A : Square h z) : Factor h z z := ⟨A.base,A.nz,A.nz,A.row⟩

lemma Square.reverse (A : Square h z) : Square (revOp h) z :=
  A.base.reverse.from_square A.nz A.factor.reverse.row

lemma Square.vanish (A : Square h z) : Vanishes h z z := A.factor.vanish

def binary (z : V) := LinearMap.ker (ev z)

lemma mem_binary : u ∈ binary z ↔ ev z u = 0 := LinearMap.mem_ker

lemma Square.rank (A : Square h z) : Module.finrank ℂ (binary z) = 2 := plane_dim A.nz

lemma Square.D2 (A : Square h z) : Module.finrank ℂ (D h 2 z) = 4 := by
  have he : succ (koszulDualOp h) z ≠ ⊥ := by
    intro he
    have hm : z ∈ succ (koszulDualOp h) z := by
      rw [mem_succ,opKerQ_koszulDualOp]
      exact A.row
    rw [he,Submodule.mem_bot] at hm
    exact A.nz hm
  exact le_antisymm (A.base.pair_upper A.nz) ((Nat.add_le_add_left
    (Submodule.one_le_finrank_iff.mpr he) 3).trans (A.base.dual_pair z).ge)

/-- Three independent rows in a three-dimensional relation space. -/
structure Table (h : TwoQuditOp 3) (z : V) (R S : Pair) : Prop where
  sq : Square h z
  fst : R ∈ rowSpaceQ h
  snd : S ∈ rowSpaceQ h
  cancel : ∀ a b c : ℂ, a • tensorVecQ z z + b • R + c • S = 0 → a = 0 ∧ b = 0 ∧ c = 0

lemma Square.table_of_second (A : Square h z) (hr : R ∈ rowSpaceQ h)
    (hi : LinearIndependent ℂ ![tensorVecQ z z,R]) : ∃ S, Table h z R S := by
  let U := Submodule.span ℂ (Set.range ![tensorVecQ z z,R])
  have hU : Module.finrank ℂ U = 2 := by
    unfold U
    rw [finrank_span_eq_card hi,Fintype.card_fin]
  have hh : ¬ rowSpaceQ h ≤ U := by
    intro hle
    have ht := Submodule.finrank_mono hle
    rw [A.base.rank,hU] at ht
    omega
  obtain ⟨S,hs,ho⟩ := Set.not_subset.mp (show ¬ (rowSpaceQ h : Set Pair) ⊆ U from hh)
  refine ⟨S,A,hr,hs,?_⟩
  intro a b c he
  have hc : c = 0 := by
    by_contra hn
    apply ho
    apply (U.smul_mem_iff hn).mp
    rw [eq_neg_of_add_eq_zero_right he]
    exact U.neg_mem (U.add_mem (U.smul_mem _ (Submodule.subset_span ⟨0,rfl⟩))
      (U.smul_mem _ (Submodule.subset_span ⟨1,rfl⟩)))
  rw [hc,zero_smul,add_zero] at he
  obtain ⟨ha,hb⟩ := LinearIndependent.pair_iff.mp hi _ _ he
  exact ⟨ha,hb,hc⟩

theorem Square.table (A : Square h z) : ∃ R S, Table h z R S := by
  obtain ⟨R,hr,hi⟩ := second_of_two (show 2 ≤ Module.finrank ℂ (rowSpaceQ h)
    by rw [A.base.rank]; decide) A.factor.nz
  exact ⟨R,A.table_of_second hr hi⟩

namespace Table

lemma reverse (T : Table h z R S) : Table (revOp h) z (flipPair R) (flipPair S) := by
  refine ⟨T.sq.reverse,(flip_relation _ _).mpr T.fst,(flip_relation _ _).mpr T.snd,?_⟩
  intro a b c he
  apply T.cancel
  have hh := congrArg flipPair he
  rwa [map_add,map_add,map_smul,map_smul,map_smul,flip_tensor,QBranch.flip_flip,QBranch.flip_flip,map_zero] at hh

lemma swap (T : Table h z R S) : Table h z S R := by
  refine ⟨T.sq,T.snd,T.fst,?_⟩
  intro a b c he
  rw [add_right_comm] at he
  obtain ⟨ha,hc,hb⟩ := T.cancel a c b he
  exact ⟨ha,hb,hc⟩

def combine (z : V) (R S : Pair) : V →ₗ[ℂ] Pair where
  toFun x := x 0 • tensorVecQ z z + x 1 • R + x 2 • S
  map_add' x y := by simp only [Pi.add_apply,add_smul]; abel
  map_smul' c x := by simp only [Pi.smul_apply,smul_add,smul_smul,smul_eq_mul,RingHom.id_apply]

lemma combine_injective (T : Table h z R S) : Function.Injective (combine z R S) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨ha,hb,hc⟩ := T.cancel (v 0) (v 1) (v 2) hv
  funext i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

lemma complete (T : Table h z R S) (hJ : J ∈ rowSpaceQ h) :
    ∃ a b c : ℂ, J = a • tensorVecQ z z + b • R + c • S := by
  have he : LinearMap.range (combine z R S) = rowSpaceQ h := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨v,rfl⟩
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ T.sq.row)
        (Submodule.smul_mem _ _ T.fst)) (Submodule.smul_mem _ _ T.snd)
    rw [LinearMap.finrank_range_of_inj T.combine_injective,Module.finrank_fin_fun,T.sq.base.rank]
  rw [← he] at hJ
  obtain ⟨v,hv⟩ := hJ
  exact ⟨v 0,v 1,v 2,hv.symm⟩

theorem pair (T : Table h z R S) (M : Pair) :
    M ∈ opKerQ h ↔ tensorVecQ z z ⬝ᵥ M = 0 ∧ R ⬝ᵥ M = 0 ∧ S ⬝ᵥ M = 0 := by
  rw [mem_opKerQ_iff_forall_rowSpaceQ]
  refine ⟨fun hh => ⟨hh _ T.sq.row,hh _ T.fst,hh _ T.snd⟩,?_⟩
  rintro ⟨hz,hr,hs⟩ J hj
  obtain ⟨a,b,c,rfl⟩ := T.complete hj
  simp only [add_dotProduct,smul_dotProduct,hz,hr,hs,smul_zero,add_zero]

lemma dot_first (M : Pair) (u v : V) : M ⬝ᵥ tensorVecQ u v = ev v (firstEval u M) := by
  rw [dotProduct_comm,← QSkew.val₂_sum]
  rfl

lemma dot_last (M : Pair) (u v : V) : M ⬝ᵥ tensorVecQ u v = ev u (lastEval v M) := by
  rw [dot_first,ev_swap_pair]

theorem edge (T : Table h z R S) (u v : V) : tensorVecQ u v ∈ opKerQ h ↔
    ev z u * ev z v = 0 ∧ ev v (firstEval u R) = 0 ∧ ev v (firstEval u S) = 0 := by
  rw [T.pair,product_eval,dot_first R,dot_first S]

theorem edge' (T : Table h z R S) (u v : V) : tensorVecQ u v ∈ opKerQ h ↔
    ev z u * ev z v = 0 ∧ ev u (lastEval v R) = 0 ∧ ev u (lastEval v S) = 0 := by
  rw [T.pair,product_eval,dot_last R,dot_last S]


lemma out_indep (T : Table h z R S) (_hu : u ≠ 0) (hz : ev z u = 0)
    (hs : Module.finrank ℂ (succ h u) ≤ 1) : LinearIndependent ℂ ![firstEval u R,firstEval u S] := by
  have hm : tensorVecQ z z ∈ pencil (koszulDualOp h) u := by
    rw [pencil_eq_first,opKerQ_koszulDualOp,Submodule.mem_inf,LinearMap.mem_ker]
    exact ⟨T.sq.row,by rw [firstEval_tensor,ev_comm,hz,zero_smul]⟩
  have hr := (T.sq.base.dual_restriction u).le.trans hs
  have hh := line_rank hr T.sq.factor.nz hm
  apply LinearIndependent.pair_iff.mpr
  intro a b he
  have hm' : a • R + b • S ∈ pencil (koszulDualOp h) u := by
    rw [pencil_eq_first,opKerQ_koszulDualOp,Submodule.mem_inf,LinearMap.mem_ker,
      map_add,map_smul,map_smul]
    exact ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ T.fst) (Submodule.smul_mem _ _ T.snd),he⟩
  rw [hh] at hm'
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm'
  exact (T.cancel (-c) a b (by rw [neg_smul,add_assoc,← hc,neg_add_cancel])).2

lemma in_indep (T : Table h z R S) (hv : v ≠ 0) (hz : ev z v = 0)
    (hp : Module.finrank ℂ (pred h v) ≤ 1) : LinearIndependent ℂ ![lastEval v R,lastEval v S] := by
  rw [← succ_rev] at hp
  have he := T.reverse.out_indep hv hz hp
  rwa [first_flip,first_flip] at he

lemma out_rows (T : Table h z R S) (hu : ev z u = 0)
    (hx : firstEval u R = 0) (hy : firstEval u S = 0) : u = 0 := by
  by_contra hn
  exact no_loop T.sq.base.finite hn ((T.edge u u).mpr (by rw [hu,hx,hy,map_zero]; simp))

lemma in_cols (T : Table h z R S) (hv : ev z v = 0)
    (hx : lastEval v R = 0) (hy : lastEval v S = 0) : v = 0 :=
  T.reverse.out_rows hv ((first_flip _ _).trans hx) ((first_flip _ _).trans hy)

/-- Evaluations on two equations, with the first letter in the
binary plane. -/
def binaryMap (z : V) (R S : Pair) (v : V) : binary z →ₗ[ℂ] (ℂ × ℂ) :=
  ((ev (lastEval v R)).prod (ev (lastEval v S))).comp (binary z).subtype

lemma binary_inj (T : Table h z R S) (hv : ∀ u, ev z u = 0 → tensorVecQ u v ∈ opKerQ h → u = 0) :
    Function.Injective (binaryMap z R S v) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hz := mem_binary.mp u.property
  apply Subtype.ext
  exact hv _ hz ((T.edge' _ _).mpr ⟨by rw [hz,zero_mul],
    (ev_comm _ _).trans (congrArg Prod.fst hu),(ev_comm _ _).trans (congrArg Prod.snd hu)⟩)

theorem binary_lift (T : Table h z R S)
    (hv : ∀ u, ev z u = 0 → tensorVecQ u v ∈ opKerQ h → u = 0) (a b : ℂ) :
    ∃ u, ev z u = 0 ∧ R ⬝ᵥ tensorVecQ u v = a ∧ S ⬝ᵥ tensorVecQ u v = b := by
  have ht : Function.Surjective (binaryMap z R S v) := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj (T.binary_inj hv),T.sq.rank,Module.finrank_prod,Module.finrank_self]
  obtain ⟨u,hu⟩ := ht (a,b)
  refine ⟨u.val,mem_binary.mp u.property,?_,?_⟩
  · rw [dot_last,ev_comm]
    exact congrArg Prod.fst hu
  · rw [dot_last,ev_comm]
    exact congrArg Prod.snd hu

lemma binary_lift' (T : Table h z R S)
    (hu : ∀ v, ev z v = 0 → tensorVecQ u v ∈ opKerQ h → v = 0) (a b : ℂ) :
    ∃ v, ev z v = 0 ∧ R ⬝ᵥ tensorVecQ u v = a ∧ S ⬝ᵥ tensorVecQ u v = b := by
  obtain ⟨v,hv,hr,hs⟩ := T.reverse.binary_lift (v := u)
    (fun v hz he => hu v hz ((edge_rev _ _ _).mp he)) a b
  rw [dot_last,last_flip] at hr hs
  exact ⟨v,hv,(dot_first _ _ _).trans hr,(dot_first _ _ _).trans hs⟩

end Table

/-- No nonzero binary predecessor, including the case of a nontarget. -/
def FreeIn (h : TwoQuditOp 3) (z v : V) : Prop :=
  ∀ u, ev z u = 0 → tensorVecQ u v ∈ opKerQ h → u = 0

def FreeOut (h : TwoQuditOp 3) (z u : V) : Prop :=
  ∀ v, ev z v = 0 → tensorVecQ u v ∈ opKerQ h → v = 0

lemma FreeIn.rank (H : FreeIn h z v) (hz : z ≠ 0) : Module.finrank ℂ (pred h v) ≤ 1 := by
  by_contra! he
  obtain ⟨u,hu,hm,hb⟩ := plane_intersection he (plane_dim hz).ge
  exact hu (H _ (LinearMap.mem_ker.mp hb) hm)

lemma FreeOut.rank (H : FreeOut h z u) (hz : z ≠ 0) : Module.finrank ℂ (succ h u) ≤ 1 := by
  by_contra! he
  obtain ⟨v,hv,hm,hb⟩ := plane_intersection he (plane_dim hz).ge
  exact hv (H _ (LinearMap.mem_ker.mp hb) hm)

lemma free_rev : FreeIn (revOp h) z v ↔ FreeOut h z v := by
  simp only [FreeIn,FreeOut,edge_rev]

lemma free_rev' : FreeOut (revOp h) z u ↔ FreeIn h z u := by
  simp only [FreeIn,FreeOut,edge_rev]

end
end QR3
end PU2
