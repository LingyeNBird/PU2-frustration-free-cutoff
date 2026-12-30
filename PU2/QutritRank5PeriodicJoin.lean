module

public import PU2.QutritRank5PeriodicCycle

@[expose] public section


/-!
# Joining two triples across the middle bond

A map from pairs to triples can be inserted into the 2|3 cut. The four
outer bonds are automatic. If the map is a two-sided inverse up to scalar,
the two boundary contractions of the remaining error vanish.
-/
namespace PU2.PeriodicFive

noncomputable section

namespace Cycle

variable {h : Op} (C : Cycle h)

def pair (d e f : I3) : PairSpace h := ⟨_,C.start d e f⟩

abbrev Extension (h : Op) := PairSpace h →ₗ[ℂ] TripleSpace h

def join (A : Extension h) (a b c d e f : I3) : ℂ :=
  (A (C.pair d e f)).val ![a,b,c]

lemma any_bond (A : Extension h) (t : II → PairSpace h)
    (ht : ∀ i, (fun j => (t j).val i) ∈ opKerQ h) (s : Fin 3 → I3) :
    (fun j => (A (t j)).val s) ∈ opKerQ h := by
  rw [mem_opKerQ_iff_forall_rowSpaceQ]
  intro r hr
  have he : ∑ j, r j • t j = 0 := by
    apply Subtype.ext
    funext i
    simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
      Pi.smul_apply,smul_eq_mul]
    exact (mem_opKerQ_iff_forall_rowSpaceQ h _).mp (ht i) r hr
  have hs := congrFun (congrArg Subtype.val (congrArg A he)) s
  rw [map_sum,map_zero] at hs
  simp only [map_smul,Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
    Pi.smul_apply,smul_eq_mul] at hs
  exact hs

lemma edge1 (A : Extension h) (c d e f : I3) :
    (fun i : II => C.join A i.1 i.2 c d e f) ∈ opKerQ h :=
  sliceSpanL3_le_opKerQ h
    (Submodule.subset_span ⟨_,(A (C.pair d e f)).2,c,rfl⟩)

lemma edge2 (A : Extension h) (a d e f : I3) :
    (fun i : II => C.join A a i.1 i.2 d e f) ∈ opKerQ h :=
  sliceSpanR3_le_opKerQ h
    (Submodule.subset_span ⟨_,(A (C.pair d e f)).2,a,rfl⟩)

lemma edge4 (A : Extension h) (a b c f : I3) :
    (fun i : II => C.join A a b c i.1 i.2 f) ∈ opKerQ h :=
  any_bond A (fun i => C.pair i.1 i.2 f) (fun i => C.third i.1 i.2 f) ![a,b,c]

lemma edge5 (A : Extension h) (a b c d : I3) :
    (fun i : II => C.join A a b c d i.1 i.2) ∈ opKerQ h :=
  any_bond A (fun i => C.pair d i.1 i.2) (fun i => C.fourth i.1 i.2 d) ![a,b,c]

def middle (A : Extension h) (r : Mat) (i j : II) : ℂ :=
  ∑ p : II, r p * C.join A i.1 i.2 p.1 p.2 j.2 j.1

lemma middle_left (A : Extension h) (r : Mat) (j : II) :
    (fun i => C.middle A r i j) ∈ opKerQ h := by
  have hm := Submodule.sum_mem (opKerQ h) (t := Finset.univ)
    (fun p _ => (opKerQ h).smul_mem (r p) (C.edge1 A p.1 p.2 j.2 j.1))
  convert hm using 1
  funext i
  simp only [middle,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

lemma middle_right (A : Extension h) (r : Mat) (i : II) :
    C.middle A r i ∈ opKerQ (revOp h) := by
  rw [mem_opKerQ_revOp_iff]
  have hm := Submodule.sum_mem (opKerQ h) (t := Finset.univ)
    (fun p _ => (opKerQ h).smul_mem (r p) (C.edge5 A i.1 i.2 p.1 p.2))
  convert hm using 1
  funext j
  simp only [middle,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

lemma join_left (A : Extension h) (z : V3) (δ : ℂ)
    (ha : ∀ M, first h z (A M) = δ • M) (b c d e f : I3) :
    ∑ a, z a * C.join A a b c d e f = δ * C.f b c d e f := by
  have he := congrFun (congrArg Subtype.val (ha (C.pair d e f))) (b,c)
  rw [first_apply] at he
  exact he

lemma join_right (A : Extension h) (z : V3) (δ : ℂ)
    (ha : ∀ Φ, A (first h z Φ) = δ • Φ) (a b c d e : I3) :
    ∑ f, z f * C.join A a b c d e f = C.η * (δ * C.f a b c d e) := by
  have he : ∑ f, z f • C.pair d e f = C.η • first h z (C.front (d,e)) := by
    apply Subtype.ext
    funext p
    simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
      Pi.smul_apply,smul_eq_mul,first_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    change z f * C.f p.1 p.2 d e f = C.η * (z f * C.f f p.1 p.2 d e)
    rw [C.shift f,mul_left_comm]
  have hs := congrFun (congrArg Subtype.val (congrArg A he)) ![a,b,c]
  simp only [map_sum,map_smul,ha,Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
    Pi.smul_apply,smul_eq_mul] at hs
  exact hs

lemma kill_left (A : Extension h) (z : V3) (δ : ℂ)
    (ha : ∀ M, first h z (A M) = δ • M) (r : Mat) (hr : r ∈ rowSpaceQ h) (j : II) :
    leftKill z (fun i => C.middle A r i j) := by
  intro b
  have he := (mem_opKerQ_iff_forall_rowSpaceQ h _).mp (C.second b j.2 j.1) r hr
  simp only [middle,Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← mul_zero δ, ← he, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_left_comm δ,← C.join_left A z δ ha,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma kill_right (A : Extension h) (z : V3) (δ : ℂ)
    (ha : ∀ Φ, A (first h z Φ) = δ • Φ) (r : Mat) (hr : r ∈ rowSpaceQ h) (i : II) :
    leftKill z (C.middle A r i) := by
  intro e
  have he := (mem_opKerQ_iff_forall_rowSpaceQ h _).mp (C.third i.1 i.2 e) r hr
  simp only [middle,Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← mul_zero C.η,← mul_zero δ] -- factor the two constants on the right
  rw [← he,dotProduct,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_left_comm δ, mul_left_comm C.η,← C.join_right A z δ ha,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma middle_nz (A : Extension h) (z : V3) (δ : ℂ) (hδ : δ ≠ 0)
    (ha : ∀ M, first h z (A M) = δ • M) (hn : ¬ IsFF1DOpenQ h 6) :
    ∃ r ∈ rowSpaceQ h, ∃ i j, C.middle A r i j ≠ 0 := by
  by_contra! none
  apply hn
  let ψ : QState 3 (Fin 6) := fun s => C.join A (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)
  refine ⟨ψ,?_,?_⟩
  · intro h0
    obtain ⟨b,c,d,e,f,hf⟩ := C.nz
    apply mul_ne_zero hδ hf
    rw [← C.join_left A z δ ha]
    exact Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _ (congrFun h0 ![a,b,c,d,e,f])
  intro i hi
  have hne : i ≠ ⟨i.val+1,hi⟩ := by intro e; have := congrArg Fin.val e; simp at this
  rw [applyTwoSiteQ_eq_zero_iff h hne]
  intro s
  fin_cases i
  · exact C.edge1 A (s 2) (s 3) (s 4) (s 5)
  · exact C.edge2 A (s 0) (s 3) (s 4) (s 5)
  · rw [mem_opKerQ_iff_forall_rowSpaceQ]
    exact fun r hr => none r hr (s 0,s 1) (s 5,s 4)
  · exact C.edge4 A (s 0) (s 1) (s 2) (s 5)
  · exact C.edge5 A (s 0) (s 1) (s 2) (s 3)
  · contradiction

end Cycle

end

end PU2.PeriodicFive
