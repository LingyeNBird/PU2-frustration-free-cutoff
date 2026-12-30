module

public import PU2.QutritRank4ReducedProducts

@[expose] public section


/-!
# A last pencil whose second direction admits no predecessor

In the non-product case use the normal of two independent rows after
reduction as the last boundary equation. This polynomial construction
permits simultaneous imposition of two conditions on the original
matrix. Its equation must give a minimal pencil, and its contraction
by the equation of Y must have no predecessor. An aY correction
makes it an actual member of the last pencil.
-/

namespace PU2
namespace QBranch
open scoped BigOperators Matrix
open Matrix QBoundary QPoly

noncomputable section

def normal (x y : V) : V :=
  ![x 1*y 2-x 2*y 1, x 2*y 0-x 0*y 2, x 0*y 1-x 1*y 0]

lemma normal_left (x y : V) : ev (normal x y) x = 0 := by
  simp [ev_apply,normal,Fin.sum_univ_three]
  ring

lemma normal_right (x y : V) : ev (normal x y) y = 0 := by
  simp [ev_apply,normal,Fin.sum_univ_three]
  ring

lemma normal_ne {x y : V} (hli : LinearIndependent ℂ ![x,y]) : normal x y ≠ 0 := by
  intro hz
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact pairLI_left_ne hli (funext h)
  have h₀ : x 1 * y 2 - x 2 * y 1 = 0 := congrFun hz 0
  have h₁ : x 2 * y 0 - x 0 * y 2 = 0 := congrFun hz 1
  have h₂ : x 0 * y 1 - x 1 * y 0 = 0 := congrFun hz 2
  apply pairLI_smul hli (r := y i / x i)
  ext j
  change y i / x i * x j = y j
  rw [div_mul_eq_mul_div,div_eq_iff hi]
  rw [mul_comm (y i),mul_comm (y j)]
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact sub_eq_zero.mp h₀ | exact sub_eq_zero.mp h₁ |
      exact sub_eq_zero.mp h₂ | exact (sub_eq_zero.mp h₀).symm |
      exact (sub_eq_zero.mp h₁).symm | exact (sub_eq_zero.mp h₂).symm

lemma normal_li {x y : V} (hn : normal x y ≠ 0) : LinearIndependent ℂ ![x,y] := by
  have hx : x ≠ 0 := by
    intro h
    apply hn
    rw [h]
    ext i
    fin_cases i <;> simp [normal]
  have hy : y ≠ 0 := by
    intro h
    apply hn
    rw [h]
    ext i
    fin_cases i <;> simp [normal]
  apply li_of_ne_ray hx hy
  intro he
  obtain ⟨c,rfl⟩ := scalar_of_ray he
  apply hn
  ext i
  fin_cases i <;> simp [normal] <;> ring

lemma ev_comm (x y : V) : ev x y = ev y x := dotProduct_comm x y

lemma planes_same_normal {z w : V} (hz : z ≠ 0) (hw : w ≠ 0)
    (he : LinearMap.ker (ev z) = LinearMap.ker (ev w)) : ray z = ray w := by
  by_contra hn
  obtain ⟨v,h₁,h₂⟩ := sep_eval (li_of_ne_ray hz hw hn)
  rw [ev_comm] at h₁ h₂
  exact h₁ (LinearMap.mem_ker.mp (he.symm ▸ LinearMap.mem_ker.mpr h₂))

lemma normal_unique {x y z : V} (hli : LinearIndependent ℂ ![x,y])
    (hz : z ≠ 0) (hx : ev z x = 0) (hy : ev z y = 0) :
    ray z = ray (normal x y) := by
  let P : Plane := ⟨_,plane_dim hz⟩
  let Q : Plane := ⟨_,plane_dim (normal_ne hli)⟩
  exact planes_same_normal hz (normal_ne hli) (P.eq_of_points Q hli
    (LinearMap.mem_ker.mpr hx) (LinearMap.mem_ker.mpr hy)
    (LinearMap.mem_ker.mpr (normal_left _ _)) (LinearMap.mem_ker.mpr (normal_right _ _)))

lemma normal_curve {x y : ℂ → V} (hx : Curve x) (hy : Curve y) :
    Curve fun t => normal (x t) (y t) := by
  apply Curve.of_coord
  intro i
  fin_cases i
  · exact ((hx.coord 1).mul (hy.coord 2)).sub ((hx.coord 2).mul (hy.coord 1))
  · exact ((hx.coord 2).mul (hy.coord 0)).sub ((hx.coord 0).mul (hy.coord 2))
  · exact ((hx.coord 0).mul (hy.coord 1)).sub ((hx.coord 1).mul (hy.coord 0))

def rowSpace (M : Pair) := Submodule.span ℂ (Set.range fun i => rowAt i M)
def colSpace (M : Pair) := Submodule.span ℂ (Set.range fun i => colAt i M)

lemma row_col (M : Pair) : Module.finrank ℂ (rowSpace M) = Module.finrank ℂ (colSpace M) := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => M (i,j)
  exact A.finrank_span_range_row.trans A.finrank_span_range_col.symm

lemma row_mem (M : Pair) (i : Fin 3) : rowAt i M ∈ rowSpace M :=
  Submodule.subset_span ⟨i,rfl⟩

lemma col_mem (M : Pair) (i : Fin 3) : colAt i M ∈ colSpace M :=
  Submodule.subset_span ⟨i,rfl⟩

lemma last_zero_iff (M : Pair) (z : V) :
    lastEval z M = 0 ↔ rowSpace M ≤ LinearMap.ker (ev z) := by
  constructor
  · intro he
    rw [rowSpace,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (congrFun he i)
  · intro hh
    exact funext fun i => LinearMap.mem_ker.mp (hh (row_mem M i))

lemma first_zero_iff (M : Pair) (z : V) :
    firstEval z M = 0 ↔ colSpace M ≤ LinearMap.ker (ev z) := by
  constructor
  · intro he
    rw [colSpace,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (congrFun he i)
  · intro hh
    exact funext fun i => LinearMap.mem_ker.mp (hh (col_mem M i))

lemma row_normal_vanish {M : Pair} (hl : Module.finrank ℂ (rowSpace M) ≤ 2)
    (i j : Fin 3) (hne : normal (rowAt i M) (rowAt j M) ≠ 0) :
    lastEval (normal (rowAt i M) (rowAt j M)) M = 0 := by
  have hli := normal_li hne
  have hr := rank_of_pair hli (row_mem M i) (row_mem M j)
  let S := Plane.mk _ (le_antisymm hl hr)
  let T := Plane.mk _ (plane_dim hne)
  apply (last_zero_iff _ _).mpr
  exact (S.eq_of_points T hli (row_mem M i) (row_mem M j)
    (LinearMap.mem_ker.mpr (normal_left _ _))
    (LinearMap.mem_ker.mpr (normal_right _ _))).le

namespace Fork

variable {h : TwoQuditOp 3}

lemma reduced_small (P : Fork h) (M : Pair) :
    Module.finrank ℂ (rowSpace (P.reduced M)) ≤ 2 := by
  rw [row_col]
  have he : colSpace (P.reduced M) ≤ P.Y.space := by
    rw [colSpace,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact P.remove_mem (colAt i M)
  exact (Submodule.finrank_mono he).trans_eq P.Y.rank

def rowNormal (P : Fork h) (i j : Fin 3) (M : Pair) :=
  normal (rowAt i (P.reduced M)) (rowAt j (P.reduced M))

lemma rowNormal_curve (P : Fork h) (i j : Fin 3) {f : ℂ → opKerQ h} (hf : Curve f) :
    Curve fun t => P.rowNormal i j (f t).val := by
  have hr := (hf.map (opKerQ h).subtype).map P.reduced
  exact normal_curve (hr.map (rowAt i)) (hr.map (rowAt j))

lemma rowNormal_good (P : Fork h) {z : V} (hg : P.GoodLast z)
    {M : Pair} (hm : M ∈ opKerQ h) (hz : lastEval z M = 0)
    {i j : Fin 3} (hli : LinearIndependent ℂ ![rowAt i (P.reduced M),rowAt j (P.reduced M)]) :
    Good fun N : opKerQ h => P.GoodLast (P.rowNormal i j N.val) := by
  have hh : lastEval z (P.reduced M) = 0 := by rw [P.reduced_eval,hz,map_zero]
  have hne := normal_ne hli
  have hr := normal_unique hli (P.goodLast_ne hg) (congrFun hh i) (congrFun hh j)
  obtain ⟨c,hc⟩ := scalar_of_ray hr
  have hn : c ≠ 0 := fun h0 => hne (by rw [← hc,h0,zero_smul])
  refine ⟨Stable.pull P.goodLast_stable.stable (P.rowNormal_curve i j),⟨M,hm⟩,?_⟩
  change P.GoodLast (normal _ _)
  rw [← hc]
  exact P.goodLast_scale hg hn


lemma correct_block (P : Fork h) {z : V} (hg : P.GoodLast z)
    {M : Pair} (hm : M ∈ opKerQ h) (hr : lastEval z (P.reduced M) = 0) :
    ∃ N ∈ opKerQ h, lastEval z N = 0 ∧ lastEval P.ell N = lastEval P.ell M := by
  obtain ⟨y,hy,hny⟩ := hg.2
  rw [P.reduced_eval,P.remove_iff] at hr
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hr
  let c := k / ev z y
  refine ⟨M - c • tensorVecQ P.a y,(opKerQ h).sub_mem hm
    ((opKerQ h).smul_mem _ (P.edge_Y.mp hy)),?_,?_⟩
  · rw [map_sub,map_smul,lastEval_tensor,smul_smul,div_mul_cancel₀ _ hny,hk,sub_self]
  · rw [map_sub,map_smul,lastEval_tensor,(P.ell_zero _).mpr hy,zero_smul,smul_zero,sub_zero]

theorem last_choice (P : Fork h) :
    ∃ (z : V) (M : Pair), P.GoodLast z ∧ M ∈ opKerQ h ∧ lastEval z M = 0 ∧
      ¬ HasPred h (lastEval P.ell M) := by
  obtain ⟨z,M,hg,hm,hz,hn,hcond⟩ := P.good_matrix
  by_cases hp : HasPred h (lastEval P.ell M)
  · obtain ⟨i,j,hli⟩ := two_rows hn (hcond hp)
    obtain ⟨N,hs,hno⟩ := (P.rowNormal_good hg hm hz hli).meet (good_pred_gap P)
    let w := P.rowNormal i j N.val
    have he : lastEval w (P.reduced N.val) = 0 :=
      row_normal_vanish (P.reduced_small N.val) i j (P.goodLast_ne hs)
    obtain ⟨L,hl,h₁,h₂⟩ := P.correct_block hs N.property he
    exact ⟨w,L,hs,hl,h₁,h₂.symm ▸ hno⟩
  · exact ⟨z,M,hg,hm,hz,hp⟩

def lastSpace (_P : Fork h) (z : V) : Submodule ℂ Pair :=
  opKerQ h ⊓ LinearMap.ker (lastEval z)

/-- Additional data on a last pencil. The second component d is a
non-target. The first component of the pencil is in the aY block. -/
structure Last (P : Fork h) where
  z : V
  good : P.GoodLast z
  d : V
  nd : d ≠ 0
  no : ¬ HasPred h d
  line : (P.lastSpace z).map (lastEval P.ell) = ray d
  zero : P.lastSpace z ⊓ LinearMap.ker (lastEval P.ell) ≤ P.block

lemma last_first (P : Fork h) {z : V} (hg : P.GoodLast z) :
    ∃ y ∈ P.Y.space, y ≠ 0 ∧ ev z y = 0 ∧ tensorVecQ P.a y ∈ P.lastSpace z := by
  obtain ⟨y,hy,hm,he⟩ := plane_intersection P.Y.rank.ge (plane_dim (P.goodLast_ne hg)).ge
  have hz := LinearMap.mem_ker.mp he
  exact ⟨y,hm,hy,hz,P.edge_Y.mp hm,last_eval_zero hz⟩

lemma generic_line {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {S : Submodule ℂ E} (hs : Module.finrank ℂ S ≤ 1) {v : E} (hv : v ≠ 0) (hm : v ∈ S) :
    S = Submodule.span ℂ {v} := by
  have hl : Submodule.span ℂ {v} ≤ S := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hm)
  exact (Submodule.eq_of_le_of_finrank_eq hl (le_antisymm (Submodule.finrank_mono hl)
    (by rwa [finrank_span_singleton hv]))).symm

lemma last_exists (P : Fork h) : Nonempty P.Last := by
  obtain ⟨z,M,hg,hm,hz,hno⟩ := P.last_choice
  let d := lastEval P.ell M
  have hd : d ≠ 0 := by
    intro he
    apply hno
    refine ⟨P.a,P.na,?_⟩
    change tensorVecQ P.a d ∈ _
    rw [he]
    exact (mem_succ _ _ _).mp (Submodule.zero_mem _)
  have hm' : M ∈ P.lastSpace z := ⟨hm,LinearMap.mem_ker.mpr hz⟩
  let U := (P.lastSpace z).map (lastEval P.ell)
  let T := P.lastSpace z ⊓ LinearMap.ker (lastEval P.ell)
  have hd' : d ∈ U := ⟨M,hm',rfl⟩
  obtain ⟨y,hy,hyn,_,he⟩ := P.last_first hg
  have ht : tensorVecQ P.a y ∈ T := ⟨he,last_eval_zero ((P.ell_zero _).mpr hy)⟩
  have hu : U ≠ ⊥ := fun e => hd (by simpa [e] using hd')
  have hv : T ≠ ⊥ := fun e => tensor_ne_zero P.na hyn (by simpa [e] using ht)
  have hr : Module.finrank ℂ U + Module.finrank ℂ T = 2 :=
    (Path.projection_rank (P.lastSpace z) (lastEval P.ell)).trans (onLast_dim P.hk hg.1)
  have hp : 1 ≤ Module.finrank ℂ U := Submodule.one_le_finrank_iff.mpr hu
  have hq : 1 ≤ Module.finrank ℂ T := Submodule.one_le_finrank_iff.mpr hv
  refine ⟨⟨z,hg,d,hd,hno,eq_line_of_rank_le_one (by omega : Module.finrank ℂ U ≤ 1)
    hd hd',?_⟩⟩
  have hh := generic_line (by omega : Module.finrank ℂ T ≤ 1)
    (tensor_ne_zero P.na hyn) ht
  change T ≤ _
  rw [hh,Submodule.span_le,Set.singleton_subset_iff]
  exact (P.block_mem _).mpr ⟨y,hy,rfl⟩

namespace Last
variable {P : Fork h}

lemma image_line (L : P.Last) {M : Pair} (hm : M ∈ opKerQ h)
    (hz : lastEval L.z M = 0) : lastEval P.ell M ∈ ray L.d := by
  rw [← L.line]
  exact ⟨M,⟨hm,LinearMap.mem_ker.mpr hz⟩,rfl⟩

lemma edge_zero (L : P.Last) {v : V} (he : tensorVecQ v L.d ∈ opKerQ h) : v = 0 :=
  Classical.byContradiction (fun hn => L.no ⟨v,hn,he⟩)

lemma known_block (L : P.Last) {M : Pair} (hm : M ∈ opKerQ h)
    (hz : lastEval L.z M = 0) (he : lastEval P.ell M = 0) : M ∈ P.block :=
  L.zero ⟨⟨hm,LinearMap.mem_ker.mpr hz⟩,LinearMap.mem_ker.mpr he⟩

lemma column (L : P.Last) {M : Pair} (hm : M ∈ opKerQ h)
    (hz : lastEval L.z M = 0) (he : lastEval P.ell M = 0) (i : Fin 3) :
    colAt i M ∈ ray P.a := by
  obtain ⟨y,_,rfl⟩ := (P.block_mem _).mp (L.known_block hm hz he)
  exact Submodule.mem_span_singleton.mpr ⟨y i,funext fun j => mul_comm _ _⟩

lemma vanish_rows (L : P.Last) {M : Pair} (hm : M ∈ opKerQ h)
    (he : ∀ i, rowAt i M ∈ ray L.d) : M = 0 := by
  have hh (i : Fin 3) : ∃ c : ℂ, c • L.d = rowAt i M :=
    Submodule.mem_span_singleton.mp (he i)
  choose c hc using hh
  have hM : tensorVecQ c L.d = M := funext fun p => congrFun (hc p.1) p.2
  have h0 := L.edge_zero (hM.symm ▸ hm)
  rw [← hM,h0]
  ext p
  simp [tensorVecQ]

lemma known_row (L : P.Last) {M : Pair} (hm : M ∈ opKerQ h)
    (hz : lastEval L.z M = 0) (he : lastEval P.ell M = 0) (i : Fin 3) :
    rowAt i M ∈ P.Y.space := by
  obtain ⟨y,hy,rfl⟩ := (P.block_mem _).mp (L.known_block hm hz he)
  exact P.Y.space.smul_mem (P.a i) hy

end Last
end Fork
end
end QBranch
end PU2
