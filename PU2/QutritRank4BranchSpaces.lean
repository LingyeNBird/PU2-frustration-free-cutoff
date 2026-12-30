module

public import PU2.QutritRank4Theory

@[expose] public section


/-!
# Product edges, branching planes and incidences

All edges are tensor membership in the actual physical kernel. We allow
zero arguments in the linear spaces of predecessors and successors, and
require nonzero representatives only at projective arguments.
-/

namespace PU2
namespace QBranch
open scoped BigOperators Matrix
open Matrix

noncomputable section

variable {d : ℕ}

def pred (h : TwoQuditOp d) (v : Qudit d) : Submodule ℂ (Qudit d) where
  carrier := {u | tensorVecQ u v ∈ opKerQ h}
  add_mem' := by
    intro u w hu hw
    have eq : tensorVecQ (u+w) v = tensorVecQ u v + tensorVecQ w v := by
      ext p
      simp [tensorVecQ, add_mul]
    simp only [Set.mem_ofPred_eq]
    exact eq.symm ▸ (opKerQ h).add_mem hu hw
  zero_mem' := by
    have eq : tensorVecQ 0 v = 0 := by ext p; simp [tensorVecQ]
    simp only [Set.mem_ofPred_eq]
    exact eq.symm ▸ (opKerQ h).zero_mem
  smul_mem' := by
    intro c u hu
    have eq : tensorVecQ (c • u) v = c • tensorVecQ u v := by
      ext p
      simp [tensorVecQ, mul_assoc]
    simp only [Set.mem_ofPred_eq]
    exact eq.symm ▸ (opKerQ h).smul_mem c hu

def succ (h : TwoQuditOp d) (u : Qudit d) : Submodule ℂ (Qudit d) where
  carrier := {v | tensorVecQ u v ∈ opKerQ h}
  add_mem' := by
    intro v w hv hw
    have eq : tensorVecQ u (v+w) = tensorVecQ u v + tensorVecQ u w := by
      ext p
      simp [tensorVecQ, mul_add]
    simp only [Set.mem_ofPred_eq]
    exact eq.symm ▸ (opKerQ h).add_mem hv hw
  zero_mem' := by
    have eq : tensorVecQ u 0 = 0 := by ext p; simp [tensorVecQ]
    simp only [Set.mem_ofPred_eq]
    exact eq.symm ▸ (opKerQ h).zero_mem
  smul_mem' := by
    intro c v hv
    have eq : tensorVecQ u (c • v) = c • tensorVecQ u v := by
      ext p
      simp [tensorVecQ]
      ring
    simp only [Set.mem_ofPred_eq]
    exact eq.symm ▸ (opKerQ h).smul_mem c hv

lemma mem_pred (h : TwoQuditOp d) (u v : Qudit d) :
    u ∈ pred h v ↔ tensorVecQ u v ∈ opKerQ h := Iff.rfl

lemma mem_succ (h : TwoQuditOp d) (u v : Qudit d) :
    v ∈ succ h u ↔ tensorVecQ u v ∈ opKerQ h := Iff.rfl

lemma pred_rev (h : TwoQuditOp d) (v : Qudit d) :
    pred (revOp h) v = succ h v := by
  ext x
  rw [mem_pred, mem_succ, mem_opKerQ_revOp_iff]
  have he : (fun p : Fin d × Fin d => tensorVecQ x v (p.2,p.1)) = tensorVecQ v x := by
    ext p
    exact mul_comm _ _
  rw [he]

lemma succ_rev (h : TwoQuditOp d) (v : Qudit d) :
    succ (revOp h) v = pred h v := by
  ext x
  rw [mem_pred, mem_succ, mem_opKerQ_revOp_iff]
  have he : (fun p : Fin d × Fin d => tensorVecQ v x (p.2,p.1)) = tensorVecQ x v := by
    ext p
    exact mul_comm _ _
  rw [he]

def NoPred (h : TwoQuditOp d) : Prop :=
  ∀ v : Qudit d, v ≠ 0 → Module.finrank ℂ (pred h v) ≤ 1

def NoSucc (h : TwoQuditOp d) : Prop :=
  ∀ v : Qudit d, v ≠ 0 → Module.finrank ℂ (succ h v) ≤ 1

lemma noPred_rev (h : TwoQuditOp d) : NoPred (revOp h) ↔ NoSucc h := by
  unfold NoPred NoSucc
  rw [show pred (revOp h) = succ h from funext (pred_rev h)]

lemma noSucc_rev (h : TwoQuditOp d) : NoSucc (revOp h) ↔ NoPred h := by
  unfold NoPred NoSucc
  rw [show succ (revOp h) = pred h from funext (succ_rev h)]

lemma not_all_rev {h : TwoQuditOp d} (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    ¬ ∀ L, IsFF1DOpenQ (revOp h) L :=
  fun hall => hn fun L => (isFF1DOpenQ_revOp_iff h L).mp (hall L)

lemma no_two_cycle {h : TwoQuditOp d} (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    {x y : Qudit d} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : tensorVecQ x y ∈ opKerQ h) :
    tensorVecQ y x ∉ opKerQ h :=
  fun hyx => hn (checkerboard_1d_ff hx hy hxy hyx).1

lemma no_loop {h : TwoQuditOp d} (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    {x : Qudit d} (hx : x ≠ 0) : tensorVecQ x x ∉ opKerQ h :=
  fun hxx => no_two_cycle hn hx hx hxx hxx

lemma no_three_cycle {h : TwoQuditOp d} (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    {x y z : Qudit d} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : tensorVecQ x y ∈ opKerQ h) (hyz : tensorVecQ y z ∈ opKerQ h) :
    tensorVecQ z x ∉ opKerQ h := by
  intro hzx
  exact hn (period3_of_segre_self_proj hx hy hz hxy hyz hzx)

lemma eq_line_of_rank_le_one {S : Submodule ℂ (Qudit d)}
    (hs : Module.finrank ℂ S ≤ 1) {x : Qudit d} (hx : x ≠ 0) (hm : x ∈ S) :
    S = Submodule.span ℂ {x} := by
  have hl : Submodule.span ℂ {x} ≤ S :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hm)
  symm
  exact Submodule.eq_of_le_of_finrank_eq hl (le_antisymm (Submodule.finrank_mono hl)
    (by rwa [finrank_span_singleton hx]))

lemma pred_unique {h : TwoQuditOp d} (hp : NoPred h)
    {u v w : Qudit d} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : tensorVecQ u v ∈ opKerQ h) (hwv : tensorVecQ w v ∈ opKerQ h) :
    ∃ c : ℂ, c • u = w := by
  have he := eq_line_of_rank_le_one (hp v hv) hu ((mem_pred h u v).mpr huv)
  exact Submodule.mem_span_singleton.mp (he ▸ (mem_pred h w v).mpr hwv)

lemma succ_unique {h : TwoQuditOp d} (hp : NoSucc h)
    {u v w : Qudit d} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : tensorVecQ u v ∈ opKerQ h) (huw : tensorVecQ u w ∈ opKerQ h) :
    ∃ c : ℂ, c • v = w := by
  have he := eq_line_of_rank_le_one (hp u hu) hv ((mem_succ h u v).mpr huv)
  exact Submodule.mem_span_singleton.mp (he ▸ (mem_succ h u w).mpr huw)

lemma plane_intersection {S T : Submodule ℂ (Qudit 3)}
    (hs : 2 ≤ Module.finrank ℂ S) (ht : 2 ≤ Module.finrank ℂ T) :
    ∃ x : Qudit 3, x ≠ 0 ∧ x ∈ S ∧ x ∈ T := by
  have hd : Module.finrank ℂ (Qudit 3) = 3 := Module.finrank_fin_fun ℂ
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq S T
  have hle := Submodule.finrank_le (S ⊔ T)
  have hp : S ⊓ T ≠ ⊥ := by
    intro he
    rw [he,finrank_bot] at hsum
    omega
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  exact ⟨x,hn,hx.1,hx.2⟩

lemma pred_lt_top {h : TwoQuditOp 3} (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    {x : Qudit 3} (hx : x ≠ 0) : Module.finrank ℂ (pred h x) ≤ 2 := by
  have hne : pred h x ≠ ⊤ := fun ht => no_loop hn hx
    ((mem_pred h x x).mp (ht.symm ▸ Submodule.mem_top))
  have hl := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
  rw [finrank_top, Module.finrank_fin_fun] at hl
  omega

lemma succ_lt_top {h : TwoQuditOp 3} (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    {x : Qudit 3} (hx : x ≠ 0) : Module.finrank ℂ (succ h x) ≤ 2 := by
  have hl := pred_lt_top (not_all_rev hn) hx
  rwa [pred_rev] at hl

lemma binary_kernel_bound {h : TwoQuditOp 3} (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (S : Submodule ℂ (Qudit 3)) (hs : Module.finrank ℂ S = 2) :
    Module.finrank ℂ ↥(opKerQ h ⊓ tensorSubspace S S) ≤ 2 := by
  by_contra! hgt
  exact hn (qubit_subspace_dimK_ge_three_imp_prodState h S hs hgt).2


/-- If there are no planes of predecessors, there can be only one
projective direction of genuine successor branching. -/
lemma only_one_successor_branch {h : TwoQuditOp 3} (hp : NoPred h)
    {x y : Qudit 3} (hx : x ≠ 0)
    (hs : 2 ≤ Module.finrank ℂ (succ h x)) (ht : 2 ≤ Module.finrank ℂ (succ h y)) :
    ∃ c : ℂ, c • x = y := by
  obtain ⟨u,hu,hxu,hyu⟩ := plane_intersection hs ht
  exact pred_unique hp hx hu ((mem_succ h x u).mp hxu) ((mem_succ h y u).mp hyu)

lemma only_one_predecessor_branch {h : TwoQuditOp 3} (hp : NoSucc h)
    {x y : Qudit 3} (hx : x ≠ 0)
    (hs : 2 ≤ Module.finrank ℂ (pred h x)) (ht : 2 ≤ Module.finrank ℂ (pred h y)) :
    ∃ c : ℂ, c • x = y := by
  obtain ⟨u,hu,hux,huy⟩ := plane_intersection hs ht
  exact succ_unique hp hu hx ((mem_pred h u x).mp hux) ((mem_pred h u y).mp huy)

/-- An actual pair of branching directions. The spaces themselves are
uniquely determined, so no bases enter the incidence statements. -/
structure BranchPair (h : TwoQuditOp 3) where
  a : Qudit 3
  b : Qudit 3
  ha : a ≠ 0
  hb : b ≠ 0
  out_dim : Module.finrank ℂ (succ h a) = 2
  in_dim : Module.finrank ℂ (pred h b) = 2

lemma branch_pair_of_both {h : TwoQuditOp 3} (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hp : ¬ NoPred h) (hs : ¬ NoSucc h) : Nonempty (BranchPair h) := by
  simp only [NoPred, not_forall, not_le] at hp
  simp only [NoSucc, not_forall, not_le] at hs
  obtain ⟨a,ha,hsa⟩ := hs
  obtain ⟨b,hb,hpb⟩ := hp
  exact ⟨⟨a,b,ha,hb,le_antisymm (succ_lt_top hn ha) hsa,
    le_antisymm (pred_lt_top hn hb) hpb⟩⟩

namespace BranchPair

variable {h : TwoQuditOp 3}

def X (P : BranchPair h) := pred h P.b
def Y (P : BranchPair h) := succ h P.a

lemma incident (P : BranchPair h) : P.a ∈ P.X ↔ P.b ∈ P.Y := Iff.rfl

lemma a_outside (P : BranchPair h) (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    P.a ∉ P.Y := no_loop hn P.ha

lemma b_outside (P : BranchPair h) (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    P.b ∉ P.X := no_loop hn P.hb

lemma middle (P : BranchPair h) :
    ∃ t : Qudit 3, t ≠ 0 ∧ tensorVecQ P.a t ∈ opKerQ h ∧
      tensorVecQ t P.b ∈ opKerQ h := by
  obtain ⟨t,ht,h₁,h₂⟩ := plane_intersection P.out_dim.ge P.in_dim.ge
  exact ⟨t,ht,h₁,h₂⟩

lemma no_return (P : BranchPair h) (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    tensorVecQ P.b P.a ∉ opKerQ h := by
  obtain ⟨t,ht,h₁,h₂⟩ := P.middle
  exact no_three_cycle hn P.ha ht P.hb h₁ h₂

lemma not_proportional (P : BranchPair h) (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    P.a ∉ Submodule.span ℂ {P.b} := by
  intro hmem
  obtain ⟨c,he⟩ := Submodule.mem_span_singleton.mp hmem
  obtain ⟨t,ht,h₁,h₂⟩ := P.middle
  have ha : P.a ∈ succ h t := he ▸ (succ h t).smul_mem c ((mem_succ _ _ _).mpr h₂)
  exact no_two_cycle hn P.ha ht h₁ ha

lemma middle_not_on_a (P : BranchPair h) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    {t : Qudit 3} (_ht : t ≠ 0) (hat : tensorVecQ P.a t ∈ opKerQ h) :
    P.a ∉ Submodule.span ℂ {t} := by
  intro hmem
  obtain ⟨c,he⟩ := Submodule.mem_span_singleton.mp hmem
  apply no_loop hn P.ha
  have h₁ : t ∈ P.Y := hat
  have h₂ : P.a ∈ P.Y := he ▸ P.Y.smul_mem c h₁
  exact h₂

/-- In the incident case the three consecutive directions are independent.
Indeed the intersection of the two planes is a line, a lies off the second
and b lies off the first. -/
lemma independent (P : BranchPair h) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hi : P.a ∈ P.X) {t : Qudit 3} (ht : t ≠ 0)
    (hat : tensorVecQ P.a t ∈ opKerQ h) (htb : tensorVecQ t P.b ∈ opKerQ h) :
    LinearIndependent ℂ ![P.a,t,P.b] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_three] at hc
  change c 0 • P.a + c 1 • t + c 2 • P.b = 0 at hc
  have htX : t ∈ P.X := htb
  have htY : t ∈ P.Y := hat
  have hc₂ : c 2 = 0 := by
    by_contra hne
    have hmem : c 2 • P.b ∈ P.X := by
      rw [eq_neg_of_add_eq_zero_right hc]
      exact P.X.neg_mem (P.X.add_mem (P.X.smul_mem _ hi) (P.X.smul_mem _ htX))
    exact P.b_outside hn ((P.X.smul_mem_iff hne).mp hmem)
  rw [hc₂,zero_smul,add_zero] at hc
  have hc₀ : c 0 = 0 := by
    by_contra hne
    have hmem : c 0 • P.a ∈ P.Y := by
      rw [eq_neg_of_add_eq_zero_left hc]
      exact P.Y.neg_mem (P.Y.smul_mem _ htY)
    exact P.a_outside hn ((P.Y.smul_mem_iff hne).mp hmem)
  rw [hc₀,zero_smul,zero_add] at hc
  have hc₁ := (smul_eq_zero.mp hc).resolve_right ht
  intro i
  fin_cases i
  · exact hc₀
  · exact hc₁
  · exact hc₂


lemma disjoint_split (P : BranchPair h) (hi : P.a ∉ P.X) :
    IsCompl P.X (Submodule.span ℂ {P.a}) ∧ IsCompl P.Y (Submodule.span ℂ {P.b}) := by
  have aux (x : Qudit 3) (hx : x ≠ 0) (S : Submodule ℂ (Qudit 3))
      (hs : Module.finrank ℂ S = 2) (hxs : x ∉ S) :
      IsCompl S (Submodule.span ℂ {x}) := by
    have hd : Disjoint S (Submodule.span ℂ {x}) := by
      rw [Submodule.disjoint_def]
      intro v hv hm
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hm
      by_cases hc : c = 0
      · rw [hc,zero_smul]
      · exact (hxs ((S.smul_mem_iff hc).mp hv)).elim
    refine ⟨hd, codisjoint_iff.mpr ?_⟩
    apply Submodule.eq_top_of_finrank_eq
    have he := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span ℂ {x})
    rw [hd.eq_bot, finrank_bot, hs, finrank_span_singleton hx] at he
    rw [Module.finrank_fin_fun]
    omega
  exact ⟨aux _ P.ha P.X P.in_dim hi,
    aux _ P.hb P.Y P.out_dim (fun h₀ => hi (P.incident.mpr h₀))⟩

end BranchPair
end
end QBranch
end PU2
