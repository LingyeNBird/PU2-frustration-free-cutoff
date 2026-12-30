module

public import PU2.QutritRank5PeriodicContractions
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section


/-!
# Cyclic input at five sites

Choose a rotation eigenvector and keep its bilinear pair and triple slices.
Full two-site support follows from the rank-six cutoff on the exact support.
-/
namespace PU2.PeriodicFive

noncomputable section

abbrev Five := QState 3 (Fin 5)
abbrev Word5 := Fin 5 → I3

def rings (h : Op) : Submodule ℂ Five where
  carrier := {ψ | ∀ (i : Fin 5) (s : Word5), sliceQ ψ i (i+1) s ∈ opKerQ h}
  zero_mem' := fun _ _ => (opKerQ h).zero_mem
  add_mem' := fun a b i t => (opKerQ h).add_mem (a i t) (b i t)
  smul_mem' := fun c _ a i t => (opKerQ h).smul_mem c (a i t)

def turn (s : Word5) : Word5 := fun i => s (i+1)

lemma turn_patch (s : Word5) (i : Fin 5) (a b : I3) :
    turn (setTwoQ s i (i+1) a b) = setTwoQ (turn s) (i-1) i a b := by
  funext j
  simp [turn,setTwoQ,eq_sub_iff_add_eq]

def rotate (h : Op) : Module.End ℂ (rings h) where
  toFun φ := ⟨fun s => φ.val (turn s), by
    intro i s
    have hs := φ.property (i-1) (turn s)
    rw [sub_add_cancel] at hs
    convert hs using 1
    funext p
    exact congrArg φ.val (turn_patch s i p.1 p.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev F5 := I3 → I3 → I3 → I3 → I3 → ℂ

structure Cycle (h : Op) where
  f : F5
  η : ℂ
  nz : ∃ a b c d e, f a b c d e ≠ 0
  shift : ∀ a b c d e, f b c d e a = η * f a b c d e
  start : ∀ c d e, (fun p : II => f p.1 p.2 c d e) ∈ opKerQ h

variable {h : Op}

theorem has_cycle (hp : IsFF1DPeriodicQ h 5) : Nonempty (Cycle h) := by
  obtain ⟨ψ,hψ,hb⟩ := hp
  have hmem : ψ ∈ rings h := by
    intro i s
    have hi : i ≠ i+1 := by fin_cases i <;> decide
    apply (applyTwoSiteQ_eq_zero_iff h hi ψ).mp _ s
    exact hb i
  let : Nontrivial (rings h) := ⟨⟨⟨ψ,hmem⟩,0,fun e => hψ (congrArg Subtype.val e)⟩⟩
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue (rotate h)
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
  have eig := Module.End.mem_eigenspace_iff.mp hv
  have he (s : Word5) : v.val (turn s) = c * v.val s :=
    congrFun (congrArg Subtype.val eig) s
  refine ⟨fun a b c d e => v.val ![a,b,c,d,e],c,?_,?_,?_⟩
  · by_contra! h0
    apply hne
    apply Subtype.ext
    funext s
    have hw : s = ![s 0,s 1,s 2,s 3,s 4] := by funext i;fin_cases i <;> rfl
    exact (congrArg v.val hw).trans (h0 _ _ _ _ _)
  · intro a b c d e
    have hw : turn ![a,b,c,d,e] = ![b,c,d,e,a] := by funext i;fin_cases i <;> rfl
    exact (congrArg v.val hw.symm).trans (he _)
  · intro a b d
    have hv' := v.property 0 ![0,0,a,b,d]
    convert hv' using 1
    funext p
    unfold sliceQ
    apply congrArg v.val
    funext j
    fin_cases j <;> rfl

namespace Cycle

lemma phase (C : Cycle h) : C.η ≠ 0 := by
  obtain ⟨a,b,c,d,e,hne⟩ := C.nz
  intro he
  exact hne (by rw [C.shift e a b c d,he,zero_mul])

lemma second (C : Cycle h) (a d e : I3) :
    (fun p : II => C.f a p.1 p.2 d e) ∈ opKerQ h := by
  have hh := (opKerQ h).smul_mem C.η⁻¹ (C.start d e a)
  convert hh using 1
  funext p
  rw [Pi.smul_apply,smul_eq_mul,C.shift a p.1 p.2 d e,inv_mul_cancel_left₀ C.phase]

lemma third (C : Cycle h) (a b e : I3) :
    (fun p : II => C.f a b p.1 p.2 e) ∈ opKerQ h := by
  have hh := (opKerQ h).smul_mem C.η⁻¹ (C.second b e a)
  convert hh using 1
  funext p
  rw [Pi.smul_apply,smul_eq_mul,C.shift a b p.1 p.2 e,inv_mul_cancel_left₀ C.phase]

lemma fourth (C : Cycle h) (a b c : I3) :
    (fun p : II => C.f a b c p.1 p.2) ∈ opKerQ h := by
  have hh' := (opKerQ h).smul_mem C.η⁻¹ (C.third b c a)
  convert hh' using 1
  funext p
  rw [Pi.smul_apply,smul_eq_mul,C.shift a b c p.1 p.2,inv_mul_cancel_left₀ C.phase]

def opposite (C : Cycle h) : Cycle (revOp h) where
  f a b c d e := C.f e d c b a
  η := C.η⁻¹
  nz := by obtain ⟨a,b,c,d,e,hne⟩ := C.nz; exact ⟨e,d,c,b,a,hne⟩
  shift a b c d e := by rw [C.shift a e d c b, inv_mul_cancel_left₀ C.phase]
  start c d e := (mem_opKerQ_revOp_iff h _).mpr (C.fourth e d c)

lemma open5 (C : Cycle h) : IsFF1DOpenQ h 5 := by
  let ψ : Five := fun s => C.f (s 0) (s 1) (s 2) (s 3) (s 4)
  refine ⟨ψ,?_,?_⟩
  · obtain ⟨a,b,c,d,e,hne⟩ := C.nz
    exact fun he => hne (congrFun he ![a,b,c,d,e])
  intro i hi
  have hne : i ≠ ⟨i.val+1,hi⟩ := by intro e; have := congrArg Fin.val e; simp at this
  rw [applyTwoSiteQ_eq_zero_iff h hne]
  intro s
  fin_cases i
  · exact C.start (s 2) (s 3) (s 4)
  · exact C.second (s 0) (s 3) (s 4)
  · exact C.third (s 0) (s 1) (s 4)
  · exact C.fourth (s 0) (s 1) (s 2)
  · contradiction

def pairSpan (C : Cycle h) : Submodule ℂ Mat :=
  Submodule.span ℂ (Set.range (fun c : I3 × I3 × I3 =>
    fun i : II => C.f i.1 i.2 c.1 c.2.1 c.2.2))

lemma pairSpan_le (C : Cycle h) : C.pairSpan ≤ opKerQ h := by
  rw [pairSpan,Submodule.span_le]
  rintro _ ⟨⟨c,d,e⟩,rfl⟩
  exact C.start c d e

lemma pairSpan_eq (C : Cycle h) (hk : Module.finrank ℂ (opKerQ h) = 4)
    (hn : ¬ IsFF1DOpenQ h 6) : C.pairSpan = opKerQ h := by
  by_contra he
  have hr := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne C.pairSpan_le he)
  have hr' : Module.finrank ℂ C.pairSpan < 4 := hr.trans_eq hk
  let g := opOfSubspace C.pairSpan
  have hg : opKerQ g = C.pairSpan := opKerQ_opOfSubspace _
  let C' : Cycle g :=
    { f := C.f
      η := C.η
      nz := C.nz
      shift := C.shift
      start := by
        intro c d e
        rw [hg]
        exact Submodule.subset_span ⟨(c,d,e),rfl⟩ }
  have hsum := finrank_opKerQ_add_rowSpaceQ g
  rw [hg] at hsum
  change Module.finrank ℂ C.pairSpan + Module.finrank ℂ (rowSpaceQ g) = 9 at hsum
  apply hn
  exact isFF1DOpenQ_of_opKerQ_le (hg.le.trans C.pairSpan_le)
    (qutrit_rank_ge_six_cutoff_upper g (by omega) C'.open5 6)

/-- Triples on the left, indexed by the pair on the right. -/
def front (C : Cycle h) (p : II) : TripleSpace h :=
  ⟨fun s => C.f (s 0) (s 1) (s 2) p.1 p.2, by
    intro i hi
    have hne : i ≠ ⟨i.val+1,hi⟩ := by intro e; have := congrArg Fin.val e; simp at this
    rw [applyTwoSiteQ_eq_zero_iff h hne]
    intro s
    fin_cases i
    · exact C.start (s 2) p.1 p.2
    · exact C.second (s 0) p.1 p.2
    · contradiction⟩

def back (C : Cycle h) (p : II) : TripleSpace h :=
  ⟨fun s => C.f p.1 p.2 (s 0) (s 1) (s 2), by
    intro i hi
    have hne : i ≠ ⟨i.val+1,hi⟩ := by intro e; have := congrArg Fin.val e; simp at this
    rw [applyTwoSiteQ_eq_zero_iff h hne]
    intro s
    fin_cases i
    · exact C.third p.1 p.2 (s 2)
    · exact C.fourth p.1 p.2 (s 0)
    · contradiction⟩

end Cycle

end

end PU2.PeriodicFive
