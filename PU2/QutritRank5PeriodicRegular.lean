module

public import PU2.QutritRank5PeriodicCycle
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section


/-!
# Rank under cyclic cuts of a five-site state
-/

namespace PU2.PeriodicFive
noncomputable section

/-- Equality of row and column span dimensions for an unbundled matrix. -/
lemma swap_dim {ι κ : Type} [Fintype ι] [Fintype κ] (A : ι → κ → ℂ) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range A)) =
    Module.finrank ℂ (Submodule.span ℂ (Set.range (fun j i => A i j))) := by
  classical
  let M : Matrix ι κ ℂ := Matrix.of A
  exact (Matrix.finrank_span_range_row M).trans (Matrix.finrank_span_range_col M).symm

/-- A spanning statement stated on the underlying vectors. -/
lemma span_in {ι U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (S : Submodule ℂ U) (v : ι → S)
    (hv : Module.finrank ℂ (Submodule.span ℂ (Set.range (fun i => (v i).val))) =
      Module.finrank ℂ S) :
    Submodule.span ℂ (Set.range v) = ⊤ := by
  let P := Submodule.span ℂ (Set.range v)
  have he : P.map S.subtype = Submodule.span ℂ (Set.range (fun i => (v i).val)) := by
    unfold P
    rw [Submodule.map_span, ← Set.range_comp];rfl
  have hd := (Submodule.equivMapOfInjective S.subtype Subtype.val_injective P).finrank_eq
  rw [he,hv] at hd
  exact Submodule.eq_top_of_finrank_eq hd

lemma image_rank {ι U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (S : Submodule ℂ W) (f : U →ₗ[ℂ] S) (v : ι → U)
    (hv : Submodule.span ℂ (Set.range v) = ⊤) :
    Module.finrank ℂ (LinearMap.range f) =
      Module.finrank ℂ (Submodule.span ℂ (Set.range (fun i => (f (v i)).val))) := by
  have he : (LinearMap.range f).map S.subtype =
      Submodule.span ℂ (Set.range (fun i => (f (v i)).val)) := by
    rw [← Submodule.map_top, ← hv, Submodule.map_span, Submodule.map_span,
      ← Set.range_comp, ← Set.range_comp]
    rfl
  rw [← he]
  exact (Submodule.equivMapOfInjective S.subtype Subtype.val_injective _).finrank_eq

namespace Cycle

variable {h : Op} (C : Cycle h)

/-- The 2|3 cut need not list distinct coordinates of the triple more than
once in the proof. The reindexing is between two curried descriptions. -/
def flat (p : II) (s : Fin 3 → I3) : ℂ := C.f p.1 p.2 (s 0) (s 1) (s 2)

lemma back_span (hk : Module.finrank ℂ (opKerQ h) = 4)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 4)
    (hn : ¬ IsFF1DOpenQ h 6) : Submodule.span ℂ (Set.range C.back) = ⊤ := by
  apply span_in
  change Module.finrank ℂ (Submodule.span ℂ (Set.range C.flat)) = _
  rw [swap_dim]
  have he : Set.range (fun s p => C.flat p s) =
      Set.range (fun c : I3 × I3 × I3 => fun i : II => C.f i.1 i.2 c.1 c.2.1 c.2.2) := by
    ext v
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨(s 0,s 1,s 2),rfl⟩
    · rintro ⟨⟨c,d,e⟩,rfl⟩
      exact ⟨![c,d,e],rfl⟩
  rw [he]
  change Module.finrank ℂ C.pairSpan = _
  rw [C.pairSpan_eq hk hn,hk,hg]

lemma front_span (hk : Module.finrank ℂ (opKerQ h) = 4)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 4)
    (hn : ¬ IsFF1DOpenQ h 6) : Submodule.span ℂ (Set.range C.front) = ⊤ := by
  have he (p : II) : C.front p = C.η^2 • C.back p := by
    apply Subtype.ext
    funext s
    change C.f (s 0) (s 1) (s 2) p.1 p.2 = C.η^2 * C.f p.1 p.2 (s 0) (s 1) (s 2)
    rw [C.shift p.2, C.shift p.1]
    ring
  apply top_unique
  rw [← C.back_span hk hg hn, Submodule.span_le]
  rintro _ ⟨p,rfl⟩
  have hs := (Submodule.span ℂ (Set.range C.front)).smul_mem (C.η^2)⁻¹
    (show C.front p ∈ Submodule.span ℂ (Set.range C.front) from Submodule.subset_span (Set.mem_range_self p))
  rwa [he, inv_smul_smul₀ (pow_ne_zero 2 C.phase)] at hs

include C

lemma same_rank (hk : Module.finrank ℂ (opKerQ h) = 4)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 4)
    (hn : ¬ IsFF1DOpenQ h 6) (z : V3) :
    Module.finrank ℂ (LinearMap.range (first h z)) =
    Module.finrank ℂ (LinearMap.range (last h z)) := by
  rw [image_rank _ _ _ (C.back_span hk hg hn),image_rank _ _ _ (C.front_span hk hg hn)]
  rw [swap_dim]
  rfl

lemma regular (hk : Module.finrank ℂ (opKerQ h) = 4)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 4)
    (hn : ¬ IsFF1DOpenQ h 6) (hs : ¬ BothSing3 h) : Regular h := by
  refine ⟨hk,hg,?_,hn⟩
  by_contra bad
  apply hs
  have deficient (z : V3) : ¬ Function.Injective (first h z) ∧ ¬ Function.Injective (last h z) := by
    have eq := C.same_rank hk hg hn z
    have he : Module.finrank ℂ (TripleSpace h) = Module.finrank ℂ (PairSpace h) :=
      hg.trans hk.symm
    have hf : Function.Injective (first h z) ↔
        Module.finrank ℂ (LinearMap.range (first h z)) = 4 := by
      constructor
      · intro hh;rw [LinearMap.finrank_range_of_inj hh,hg]
      intro hh
      apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr
      exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (hh.trans hk.symm))
    have hl : Function.Injective (last h z) ↔
        Module.finrank ℂ (LinearMap.range (last h z)) = 4 := by
      constructor
      · intro hh;rw [LinearMap.finrank_range_of_inj hh,hg]
      intro hh
      apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr
      exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (hh.trans hk.symm))
    have go (hf' : Function.Injective (first h z)) (hl' : Function.Injective (last h z)) : False :=
      bad ⟨z,⟨hf',(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hf'⟩,
        ⟨hl',(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hl'⟩⟩
    exact ⟨fun hf' => go hf' (hl.mpr (eq.symm.trans (hf.mp hf'))),
      fun hl' => go (hf.mpr (eq.trans (hl.mp hl'))) hl'⟩
  constructor
  · intro z
    have hx := (deficient z).1
    rw [injective_iff_map_eq_zero] at hx
    push Not at hx
    obtain ⟨Φ,hΦ,hne⟩ := hx
    refine ⟨Φ.val,Φ.2,fun he => hne (Subtype.ext he),?_⟩
    funext p
    exact (first_apply z Φ p).symm.trans (congrFun (congrArg Subtype.val hΦ) p)
  · intro z
    have hx := (deficient z).2
    rw [injective_iff_map_eq_zero] at hx
    push Not at hx
    obtain ⟨Φ,hΦ,hne⟩ := hx
    refine ⟨Φ.val,Φ.2,fun he => hne (Subtype.ext he),?_⟩
    funext p
    exact (last_apply z Φ p).symm.trans (congrFun (congrArg Subtype.val hΦ) p)

lemma reg_rev (reg : Regular h) : Regular (revOp h) := by
  have hk := (finrank_opKerQ_revOp_b4 h).trans reg.pairs
  have hg := (finrank_gs_revOp_b4 h 3).trans reg.triples
  have hn := fun hc => reg.dead ((isFF1DOpenQ_revOp_iff h 6).mp hc)
  refine C.opposite.regular hk hg hn ?_
  intro hb
  exact hn (qutrit_dimK_four_g3_ge_four_both_sing_ff _ hk hg.ge C.opposite.open5 hb 6)

end Cycle

end

end PU2.PeriodicFive
