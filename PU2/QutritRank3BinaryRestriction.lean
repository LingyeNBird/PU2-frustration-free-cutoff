module

public import PU2.QutritRank3TerminalEdge

@[expose] public section


/-!
# Relations vanishing on the squares of a plane

For a finite rank-three interaction, at most one independent relation
can vanish on all squares in a binary plane. Otherwise the remaining
scalar quadratic has a projective root on that plane and gives a product
loop. In particular neither end of a product relation branches, and
two consecutive product relations must belong to a single square ray.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped Matrix BigOperators
noncomputable section

variable {h : TwoQuditOp 3} {a b c d x y z : V} {M N : Pair}

def silent (h : TwoQuditOp 3) (a : V) : Submodule ℂ Pair where
  carrier := {M | M ∈ rowSpaceQ h ∧ ∀ x : V, ev a x = 0 → M ⬝ᵥ tensorVecQ x x = 0}
  add_mem' {M N} hm hn := by
    refine ⟨Submodule.add_mem _ hm.1 hn.1,?_⟩
    intro x hx
    rw [add_dotProduct,hm.2 x hx,hn.2 x hx,add_zero]
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ => zero_dotProduct _⟩
  smul_mem' c M hm := by
    refine ⟨Submodule.smul_mem _ _ hm.1,?_⟩
    intro x hx
    rw [smul_dotProduct,hm.2 x hx,smul_zero]

lemma silent_le (h : TwoQuditOp 3) (a : V) : silent h a ≤ rowSpaceQ h := fun _ hm => hm.1

lemma silent_at (hm : M ∈ silent h a) (hx : ev a x = 0) :
    M ⬝ᵥ tensorVecQ x x = 0 := hm.2 x hx

lemma quad_plane (ha : a ≠ 0) (M : Pair) :
    ∃ x : V, x ≠ 0 ∧ ev a x = 0 ∧ M ⬝ᵥ tensorVecQ x x = 0 := by
  obtain ⟨u,v,hu,hv,hi⟩ := two_of_rank (plane_dim ha).ge
  obtain ⟨s,t,hn,he⟩ := exists_quad_root_c2 (M ⬝ᵥ tensorVecQ u u)
    (M ⬝ᵥ tensorVecQ u v + M ⬝ᵥ tensorVecQ v u) (M ⬝ᵥ tensorVecQ v v)
  refine ⟨s • u + t • v,QSkew.mixed_ne hi hn,?_,?_⟩
  · rw [map_add,map_smul,map_smul,LinearMap.mem_ker.mp hu,LinearMap.mem_ker.mp hv,
      smul_zero,smul_zero,zero_add]
  · simp only [tensor_add_left,tensor_add_right,tensor_scale_left,tensor_scale_right,
      dotProduct_add,dotProduct_smul,smul_eq_mul]
    linear_combination he

lemma FinCase.visible (F : FinCase h) (ha : a ≠ 0) :
    ∃ M ∈ rowSpaceQ h, M ∉ silent h a := by
  obtain ⟨u,_,hu,_,hi⟩ := two_of_rank (plane_dim ha).ge
  by_contra! he
  apply no_loop F.finite (pairLI_left_ne hi)
  rw [mem_opKerQ_iff_forall_rowSpaceQ]
  exact fun M hm => silent_at (he M hm) (LinearMap.mem_ker.mp hu)

theorem FinCase.silent_rank (F : FinCase h) (ha : a ≠ 0) :
    Module.finrank ℂ (silent h a) ≤ 1 := by
  by_contra! hgt
  obtain ⟨M,hM,hne⟩ := F.visible ha
  let S := silent h a ⊔ Submodule.span ℂ {M}
  have hlt : silent h a < S := by
    apply lt_of_le_of_ne le_sup_left
    intro he
    exact hne (he.symm ▸ (show M ∈ S from
      Submodule.mem_sup_right (Submodule.subset_span (by simp))))
  have hr := Submodule.finrank_lt_finrank_of_lt hlt
  have hle : S ≤ rowSpaceQ h := sup_le (silent_le _ _)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hM))
  have hu := Submodule.finrank_mono hle
  have hs : S = rowSpaceQ h := Submodule.eq_of_le_of_finrank_eq hle
    (le_antisymm hu (F.rank.le.trans (by omega)))
  obtain ⟨x,hx,hax,hm⟩ := quad_plane ha M
  apply no_loop F.finite hx
  rw [mem_opKerQ_iff_forall_rowSpaceQ]
  intro N hN
  rw [← hs] at hN
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hN
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [add_dotProduct,smul_dotProduct,hm,smul_zero,add_zero]
  exact silent_at hu hax

lemma product_eval (x y u v : V) :
    tensorVecQ x y ⬝ᵥ tensorVecQ u v = ev x u * ev y v := by
  rw [← QSkew.val₂_sum,QSkew.val₂_tensor]

lemma silent_left (hm : tensorVecQ a b ∈ rowSpaceQ h) : tensorVecQ a b ∈ silent h a :=
  ⟨hm,fun _ hx => by rw [product_eval,hx,zero_mul]⟩

lemma silent_right (hm : tensorVecQ a b ∈ rowSpaceQ h) : tensorVecQ a b ∈ silent h b :=
  ⟨hm,fun _ hx => by rw [product_eval,hx,mul_zero]⟩

lemma FinCase.proportional (F : FinCase h) (ha : a ≠ 0) (hm : M ∈ silent h a)
    (hn : M ≠ 0) (hv : N ∈ silent h a) : ∃ t : ℂ, t • M = N :=
  Submodule.mem_span_singleton.mp (line_rank (F.silent_rank ha) hn hm ▸ hv)

lemma FinCase.same_left (F : FinCase h) (ha : a ≠ 0) (hb : b ≠ 0)
    (h₁ : tensorVecQ a b ∈ rowSpaceQ h) (h₂ : tensorVecQ a c ∈ rowSpaceQ h) : c ∈ ray b := by
  obtain ⟨t,ht⟩ := F.proportional ha (silent_left h₁) (tensor_ne_zero ha hb) (silent_left h₂)
  rw [← tensor_scale_right] at ht
  exact Submodule.mem_span_singleton.mpr ⟨t,makeRight_inj ha ht⟩

lemma FinCase.same_right (F : FinCase h) (ha : a ≠ 0) (hb : b ≠ 0)
    (h₁ : tensorVecQ a b ∈ rowSpaceQ h) (h₂ : tensorVecQ c b ∈ rowSpaceQ h) : c ∈ ray a := by
  obtain ⟨t,ht⟩ := F.proportional hb (silent_right h₁) (tensor_ne_zero ha hb) (silent_right h₂)
  rw [← tensor_scale_left] at ht
  exact Submodule.mem_span_singleton.mpr ⟨t,makeLeft_inj hb ht⟩

lemma FinCase.dual_no_succ (F : FinCase h) : NoSucc (koszulDualOp h) := by
  intro a ha
  by_contra! he
  obtain ⟨b,c,hb,hc,hi⟩ := two_of_rank he
  rw [mem_succ,opKerQ_koszulDualOp] at hb hc
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (F.same_left ha (pairLI_left_ne hi) hb hc)
  exact pairLI_smul hi ht

lemma FinCase.dual_no_pred (F : FinCase h) : NoPred (koszulDualOp h) := by
  intro b hb
  by_contra! he
  obtain ⟨a,c,ha,hc,hi⟩ := two_of_rank he
  rw [mem_pred,opKerQ_koszulDualOp] at ha hc
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (F.same_right (pairLI_left_ne hi) hb ha hc)
  exact pairLI_smul hi ht

/-- Two independent products with a shared middle letter would
both vanish on the same plane. -/
theorem FinCase.consecutive (F : FinCase h) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h₁ : tensorVecQ a b ∈ rowSpaceQ h) (h₂ : tensorVecQ b c ∈ rowSpaceQ h) :
    ray a = ray b ∧ ray b = ray c := by
  obtain ⟨t,ht⟩ := F.proportional hb (silent_right h₁) (tensor_ne_zero ha hb) (silent_left h₂)
  constructor
  · obtain ⟨z,hz⟩ := ev_surjective hc 1
    rw [ev_comm] at hz
    have he := congrArg (lastEval z) ht
    rw [map_smul,lastEval_tensor,lastEval_tensor,hz,one_smul,smul_smul] at he
    exact (ray_of_mem hb (Submodule.mem_span_singleton.mpr ⟨_,he⟩)).symm
  · obtain ⟨z,hz⟩ := ev_surjective hb 1
    rw [ev_comm] at hz
    have he := congrArg (firstEval z) ht
    rw [map_smul,firstEval_tensor,firstEval_tensor,hz,one_smul,smul_smul] at he
    exact (ray_of_mem hc (Submodule.mem_span_singleton.mpr ⟨_,he⟩)).symm

lemma row_ray (hm : tensorVecQ a b ∈ rowSpaceQ h) (hx : ray a = ray c) (hy : ray b = ray d) :
    tensorVecQ c d ∈ rowSpaceQ h := by
  rw [← opKerQ_koszulDualOp] at hm ⊢
  exact ray_edge hm hx hy

lemma FinCase.consecutive_square (F : FinCase h) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h₁ : tensorVecQ a b ∈ rowSpaceQ h) (h₂ : tensorVecQ b c ∈ rowSpaceQ h) :
    tensorVecQ b b ∈ rowSpaceQ h :=
  row_ray h₁ (F.consecutive ha hb hc h₁ h₂).1 rfl

/-- The same argument identifies a pair from the products obtained by
tensoring its rows with a fixed nonzero last letter. -/
theorem FinCase.row_factor (F : FinCase h) (hm : M ≠ 0) (hz : z ≠ 0)
    (hr : ∀ i, tensorVecQ (rowAt i M) z ∈ rowSpaceQ h) :
    ∃ a b : V, a ≠ 0 ∧ b ≠ 0 ∧ M = tensorVecQ a b ∧ tensorVecQ b z ∈ rowSpaceQ h := by
  obtain ⟨i,hi⟩ := nonzero_row hm
  obtain ⟨a,ha⟩ := row_direction (M := M)
    (fun j => F.same_right hi hz (hr i) (hr j))
  refine ⟨a,rowAt i M,?_,hi,ha,hr i⟩
  intro hz'
  apply hm
  rw [ha,hz']
  ext p
  simp [tensorVecQ]


/-- Tensor-coordinate form of a dual cubic with fixed first pair. -/
def append (M : Pair) (z : V) : QState 3 (Fin 3) :=
  fun t => M (t 0,t 1) * z (t 2)

lemma append_tensor (x y z : V) : append (tensorVecQ x y) z = QRecord.triple x y z := rfl

lemma last_unit (Φ : Dual3 h) (i : Fin 3) (p : Fin 3 × Fin 3) :
    (last h (unitV i) Φ).val p = Φ.val ![p.1,p.2,i] := by
  simp [last_apply,unitV,Pi.single_apply]

lemma first_unit (Φ : Dual3 h) (i : Fin 3) (p : Fin 3 × Fin 3) :
    (first h (unitV i) Φ).val p = Φ.val ![i,p.1,p.2] := by
  simp [first_apply,unitV,Pi.single_apply]

lemma append_rows {Φ : Dual3 h} (he : Φ.val = append M z) (i : Fin 3) :
    tensorVecQ (rowAt i M) z ∈ rowSpaceQ h := by
  have hh : (first h (unitV i) Φ).val = tensorVecQ (rowAt i M) z := by
    funext p
    rw [first_unit,he]
    rfl
  exact hh ▸ (first h (unitV i) Φ).property

lemma append_ne {Φ : Dual3 h} (he : Φ.val = append M z) (hn : Φ ≠ 0) : z ≠ 0 := by
  intro hz
  apply hn
  apply Subtype.ext
  rw [he,hz]
  ext t
  simp [append]

structure EndLine (h : TwoQuditOp 3) (M : Pair) : Prop where
  mem : M ∈ rowSpaceQ h
  ne : M ≠ 0
  all : ∀ Φ : Dual3 h, ∃ z, Φ.val = append M z

theorem FinCase.end_line (F : FinCase h) : ∃ M : Pair, EndLine h M := by
  obtain ⟨u,H⟩ := F.last_source
  have hk : LinearMap.ker (outgoing h u) ≠ ⊥ := by
    intro he
    have hh := F.out_rank u
    rw [he,finrank_bot,H.rank F] at hh
    omega
  obtain ⟨M,hm,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨M.val,M.property,fun he => hn (Subtype.ext he),?_⟩
  intro Φ
  choose z hz using fun i => H.last_line F hm hn Φ (unitV i)
  refine ⟨z,?_⟩
  funext t
  have hh := congrFun (congrArg Subtype.val (hz (t 2))) (t 0,t 1)
  rw [last_unit] at hh
  have ht : (![t 0,t 1,t 2] : Fin 3 → Fin 3) = t := by
    ext i
    fin_cases i <;> rfl
  change z (t 2) * M.val (t 0,t 1) = Φ.val ![t 0,t 1,t 2] at hh
  rw [ht,mul_comm] at hh
  exact hh.symm

theorem EndLine.square (H : EndLine h M) (F : FinCase h)
    {Φ : Dual3 h} (hn : Φ ≠ 0) :
    ∃ z : V, z ≠ 0 ∧ tensorVecQ z z ∈ rowSpaceQ h ∧
      ∃ a : ℂ, M = a • tensorVecQ z z := by
  obtain ⟨z,hz⟩ := H.all Φ
  have hz' := append_ne hz hn
  obtain ⟨x,y,hx,hy,hM,hyz⟩ := F.row_factor H.ne hz' (append_rows hz)
  have hxy : tensorVecQ x y ∈ rowSpaceQ h := hM ▸ H.mem
  have hr := F.consecutive hx hy hz' hxy hyz
  obtain ⟨a,ha⟩ := scalar_of_ray hr.1.symm
  exact ⟨y,hy,row_ray hxy hr.1 rfl,a,by rw [hM,← ha,tensor_scale_left]⟩

end
end QR3
end PU2
