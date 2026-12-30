module

public import PU2.QutritRank4SkewH3

@[expose] public section


/-!
# A terminal edge for three qutrit relations

The outgoing evaluation at u has kernel dimension equal to the
dimension of its successor space. Every plane contains a source.
Indeed, if the evaluations at its two basis vectors were bijective,
an eigenvalue of their ratio would still produce a singular evaluation.

In a finite system some source has no two-edge continuation. Its
successor space must then be a line. The edge inclusion confines every
last contraction of every dual cubic to a single fixed relation line.
-/

namespace PU2
open scoped BigOperators Matrix

theorem finrank_g3_eq_nine_add_dual (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 6) :
    Module.finrank ℂ (GroundSpace1DOpenQ h 3) =
    9 + Module.finrank ℂ (GroundSpace1DOpenQ (koszulDualOp h) 3) := by
  have hh := finrank_opKerQ_add_rowSpaceQ h
  have hr : Module.finrank ℂ (rowSpaceQ h) = 3 := by omega
  have he := finrank_g3_add_two_mul_rank_eq_cube_add_dual h
  rw [hr] at he
  omega

namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
noncomputable section

abbrev Dual3 (h : TwoQuditOp 3) := GS (koszulDualOp h) 3

/-- A finite-dying interaction at rank three. -/
structure FinCase (h : TwoQuditOp 3) : Prop where
  dimK : Module.finrank ℂ (opKerQ h) = 6
  finite : ¬ ∀ L, IsFF1DOpenQ h L

variable {h : TwoQuditOp 3} {u v w x y : V}

lemma FinCase.rank (F : FinCase h) : Module.finrank ℂ (rowSpaceQ h) = 3 := by
  have he := finrank_opKerQ_add_rowSpaceQ h
  rw [F.dimK] at he
  omega

lemma FinCase.reverse (F : FinCase h) : FinCase (revOp h) :=
  ⟨(finrank_opKerQ_revOp_b4 h).trans F.dimK,not_all_rev F.finite⟩

lemma FinCase.regular (F : FinCase h) :
    ∃ M ∈ rowSpaceQ h, (toMat3 M).det ≠ 0 := by
  by_contra! he
  obtain ⟨u,hu,hm⟩ := qutrit_singular_rowSpace_exists_prodState h he
  exact no_loop F.finite hu hm

lemma FinCase.duality (F : FinCase h) :
    Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 9 + Module.finrank ℂ (Dual3 h) :=
  finrank_g3_eq_nine_add_dual h F.dimK

lemma FinCase.pair_dim (F : FinCase h) : dim h 2 = 3 :=
  (qutrit_dimK_six_generic_d2 h F.dimK F.finite).1

/-- Restriction of the bilinear evaluation pairing. -/
def restriction (S : Submodule ℂ V) : V →ₗ[ℂ] Module.Dual ℂ S where
  toFun x := (ev x).comp S.subtype
  map_add' x y := by
    ext z
    exact add_dotProduct x y z.val
  map_smul' a x := by
    ext z
    exact smul_dotProduct a x z.val

lemma restriction_onto (S : Submodule ℂ V) : Function.Surjective (restriction S) := by
  intro f
  obtain ⟨g,hg⟩ := f.exists_extend
  refine ⟨represent g,?_⟩
  apply LinearMap.ext
  intro z
  exact (ev_represent g z.val).trans (LinearMap.congr_fun hg z)

def perp (S : Submodule ℂ V) := LinearMap.ker (restriction S)

lemma mem_perp {S : Submodule ℂ V} : x ∈ perp S ↔ ∀ y ∈ S, ev x y = 0 := by
  rw [perp,LinearMap.mem_ker]
  exact ⟨fun he y hy => LinearMap.congr_fun he ⟨y,hy⟩,fun he =>
    LinearMap.ext fun y => he y y.property⟩

lemma perp_rank (S : Submodule ℂ V) :
    Module.finrank ℂ S + Module.finrank ℂ (perp S) = 3 := by
  have he := LinearMap.finrank_range_add_finrank_ker (restriction S)
  rw [LinearMap.range_eq_top.mpr (restriction_onto S),finrank_top,Subspace.dual_finrank_eq,
    Module.finrank_fin_fun] at he
  exact he

lemma perp_perp (S : Submodule ℂ V) : perp (perp S) = S := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro s hs
    exact mem_perp.mpr fun t ht => (ev_comm _ _).trans (mem_perp.mp ht s hs)
  · have h₁ := perp_rank S
    have h₂ := perp_rank (perp S)
    omega

abbrev outgoing (h : TwoQuditOp 3) (u : V) := left (rowSpaceQ h) u
abbrev incoming (h : TwoQuditOp 3) (v : V) := right (rowSpaceQ h) v

lemma outgoing_eq (h : TwoQuditOp 3) (u : V) (M : rowSpaceQ h) :
    outgoing h u M = firstEval u M.val := rfl

lemma incoming_eq (h : TwoQuditOp 3) (v : V) (M : rowSpaceQ h) :
    incoming h v M = lastEval v M.val := by
  funext i
  simp [incoming,right_apply,lastEval,mul_comm]

lemma edge_out (h : TwoQuditOp 3) (u v : V) :
    tensorVecQ u v ∈ opKerQ h ↔ ∀ M, ev v (outgoing h u M) = 0 := by
  rw [mem_opKerQ_iff_forall_rowSpaceQ]
  exact ⟨fun ht M => (pair_left _ _ _ M).trans (ht _ M.property),
    fun ht M hm => (pair_left _ _ _ ⟨M,hm⟩).symm.trans (ht _)⟩

lemma edge_in (h : TwoQuditOp 3) (u v : V) :
    tensorVecQ u v ∈ opKerQ h ↔ ∀ M, ev u (incoming h v M) = 0 := by
  rw [mem_opKerQ_iff_forall_rowSpaceQ]
  exact ⟨fun ht M => (pair_right _ _ _ M).trans (ht _ M.property),
    fun ht M hm => (pair_right _ _ _ ⟨M,hm⟩).symm.trans (ht _)⟩

lemma succ_perp (h : TwoQuditOp 3) (u : V) :
    succ h u = perp (LinearMap.range (outgoing h u)) := by
  ext v
  rw [mem_succ,edge_out,mem_perp]
  exact ⟨fun he _ ⟨M,hM⟩ => hM ▸ he M,fun he M => he _ (LinearMap.mem_range_self _ _)⟩

lemma pred_perp (h : TwoQuditOp 3) (v : V) :
    pred h v = perp (LinearMap.range (incoming h v)) := by
  ext u
  rw [mem_pred,edge_in,mem_perp]
  exact ⟨fun he _ ⟨M,hM⟩ => hM ▸ he M,fun he M => he _ (LinearMap.mem_range_self _ _)⟩

lemma outgoing_range (h : TwoQuditOp 3) (u : V) :
    LinearMap.range (outgoing h u) = perp (succ h u) := by rw [succ_perp,perp_perp]

lemma incoming_range (h : TwoQuditOp 3) (v : V) :
    LinearMap.range (incoming h v) = perp (pred h v) := by rw [pred_perp,perp_perp]

lemma FinCase.out_rank (F : FinCase h) (u : V) :
    Module.finrank ℂ (LinearMap.ker (outgoing h u)) = Module.finrank ℂ (succ h u) := by
  have he := LinearMap.finrank_range_add_finrank_ker (outgoing h u)
  rw [outgoing_range,F.rank] at he
  have hh := perp_rank (succ h u)
  exact Nat.add_left_cancel (he.trans (hh.symm.trans (Nat.add_comm _ _)))

lemma FinCase.in_rank (F : FinCase h) (v : V) :
    Module.finrank ℂ (LinearMap.ker (incoming h v)) = Module.finrank ℂ (pred h v) := by
  have he := LinearMap.finrank_range_add_finrank_ker (incoming h v)
  rw [incoming_range,F.rank] at he
  have hh := perp_rank (pred h v)
  exact Nat.add_left_cancel (he.trans (hh.symm.trans (Nat.add_comm _ _)))

lemma terminal_iff (h : TwoQuditOp 3) (u : V) : ¬ HasSucc h u ↔ succ h u = ⊥ := by
  constructor
  · intro ht
    exact le_bot_iff.mp fun v hv => (show v = 0 from Classical.byContradiction
      fun hn => ht ⟨v,hn,hv⟩)
  · rintro he ⟨v,hv,hvu⟩
    have hh := (mem_succ h u v).mpr hvu
    rw [he,Submodule.mem_bot] at hh
    exact hv hh

lemma FinCase.out_inj (F : FinCase h) (ht : ¬ HasSucc h u) :
    Function.Injective (outgoing h u) :=
  LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by
    rw [F.out_rank,(terminal_iff _ _).mp ht,finrank_bot]))

lemma FinCase.out_bij (F : FinCase h) (ht : ¬ HasSucc h u) :
    Function.Bijective (outgoing h u) := by
  refine ⟨F.out_inj ht,LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)⟩
  rw [LinearMap.finrank_range_of_inj (F.out_inj ht),F.rank,Module.finrank_fin_fun]

lemma outgoing_sub (h : TwoQuditOp 3) (x y : V) (t : ℂ) (M : rowSpaceQ h) :
    outgoing h (x-t • y) M = outgoing h x M - t • outgoing h y M := by
  rw [outgoing_eq,first_eval_sub,first_eval_smul]
  rfl

/-- Take one regular point of a pencil and an independent point.
An eigenvalue supplies a singular member. -/
theorem FinCase.plane_source (F : FinCase h) {S : Submodule ℂ V}
    (hs : 2 ≤ Module.finrank ℂ S) : ∃ u ∈ S, u ≠ 0 ∧ HasSucc h u := by
  obtain ⟨x,y,hx,hy,hi⟩ := two_of_rank hs
  by_cases ht : HasSucc h y
  · exact ⟨y,hy,pairLI_right_ne hi,ht⟩
  let e := LinearEquiv.ofBijective (outgoing h y) (F.out_bij ht)
  let T : Module.End ℂ (rowSpaceQ h) := e.symm.toLinearMap.comp (outgoing h x)
  have : Nontrivial (rowSpaceQ h) := Module.nontrivial_of_finrank_pos (R := ℂ)
    (by rw [F.rank]; decide)
  obtain ⟨t,he⟩ := Module.End.exists_eigenvalue T
  obtain ⟨M,hM,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  have h₀ : T M = t • M := Module.End.mem_eigenspace_iff.mp hM
  have hh := congrArg e h₀
  change e (e.symm (outgoing h x M)) = e (t • M) at hh
  rw [LinearEquiv.apply_symm_apply,map_smul] at hh
  refine ⟨x-t • y,S.sub_mem hx (S.smul_mem _ hy),
    fun hz => pairLI_smul (pairLI_flip hi) (sub_eq_zero.mp hz).symm,?_⟩
  by_contra hn
  apply hne
  apply F.out_inj hn
  rw [outgoing_sub,hh,map_zero,sub_eq_zero]
  rfl

lemma FinCase.source (F : FinCase h) : ∃ x : V, x ≠ 0 ∧ HasSucc h x := by
  obtain ⟨x,_,hx,hs⟩ := F.plane_source (S := ⊤) (by rw [finrank_top,Module.finrank_fin_fun]; decide)
  exact ⟨x,hx,hs⟩

structure LastSource (h : TwoQuditOp 3) (u : V) : Prop where
  nz : u ≠ 0
  source : HasSucc h u
  terminal : ∀ v, v ≠ 0 → tensorVecQ u v ∈ opKerQ h → ¬ HasSucc h v

theorem FinCase.last_source (F : FinCase h) : ∃ u, LastSource h u := by
  by_contra! he
  obtain ⟨x,hx,hs⟩ := F.source
  apply F.finite
  apply ff_of_closed_vertices {u | u ≠ 0 ∧ HasSucc h u} ⟨x,hx,hs⟩ (fun _ hu => hu.1)
  intro u hu
  by_contra! ht
  apply he u
  refine ⟨hu.1,hu.2,?_⟩
  intro v hv he hv'
  exact ht v ⟨hv,hv'⟩ he

lemma LastSource.rank (H : LastSource h u) (F : FinCase h) :
    Module.finrank ℂ (succ h u) = 1 := by
  have hp : succ h u ≠ ⊥ := by
    intro he
    exact (terminal_iff _ _).mpr he H.source
  have hl := Submodule.one_le_finrank_iff.mpr hp
  by_contra hn
  obtain ⟨v,hm,hv,hs⟩ := F.plane_source (S := succ h u) (lt_of_le_of_ne hl (Ne.symm hn))
  exact H.terminal v hv hm hs

lemma LastSource.kills_first (H : LastSource h u) (F : FinCase h) (Φ : Dual3 h) :
    first h u Φ = 0 := by
  obtain ⟨v,hv,he⟩ := H.source
  apply F.out_inj (H.terminal v hv he)
  have hh := first_range_le h he (LinearMap.mem_range_self _ Φ)
  rw [map_zero]
  exact LinearMap.mem_ker.mp hh

lemma LastSource.last_mem (H : LastSource h u) (F : FinCase h) (Φ : Dual3 h) (z : V) :
    last h z Φ ∈ LinearMap.ker (outgoing h u) := by
  rw [LinearMap.mem_ker,EdgeRank.commute,H.kills_first F,map_zero]

lemma line_rank {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {S : Submodule ℂ E} (hs : Module.finrank ℂ S ≤ 1) {v : E} (hv : v ≠ 0) (hm : v ∈ S) :
    S = Submodule.span ℂ {v} := by
  have hl : Submodule.span ℂ {v} ≤ S :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hm)
  symm
  exact Submodule.eq_of_le_of_finrank_eq hl (le_antisymm (Submodule.finrank_mono hl)
    (by rwa [finrank_span_singleton hv]))

lemma LastSource.last_line (H : LastSource h u) (F : FinCase h)
    {M : rowSpaceQ h} (hm : M ∈ LinearMap.ker (outgoing h u)) (hne : M ≠ 0)
    (Φ : Dual3 h) (z : V) : ∃ c : ℂ, c • M = last h z Φ := by
  have hr : Module.finrank ℂ (LinearMap.ker (outgoing h u)) ≤ 1 :=
    (F.out_rank u).le.trans (H.rank F).le
  have he := line_rank hr hne hm
  exact Submodule.mem_span_singleton.mp (he ▸ H.last_mem F Φ z)

end
end QR3
end PU2
