module

public import PU2.QutritRank5PeriodicContractions

@[expose] public section


/-!
# Two consequences of the middle-bond obstruction

This interface separates the construction from an eigenstate and the
classification of the resulting singular pencil. In the second pair
we put the final physical site first.
-/
namespace PU2.PeriodicFive

noncomputable section

open MvPolynomial

abbrev PolyArray := II → II → MP

def matrixAt (d : PolyArray) (z : V3) (a b : II) := eval z (d a b)

def innerSlice (d : PolyArray) (j k : I3) (z : V3) : Mat :=
  fun p => matrixAt d z (p.1,j) (p.2,k)

def localSeam (d : PolyArray) (j k : I3) (z : V3) : Form V3 :=
  pairForm (innerSlice d j k z)

/-- A nonzero cubic tensor error for the joining bond of two triples. -/
structure Obstruction (h : Op) (d : PolyArray) : Prop where
  left : ∀ j, Good h (fun i => d i j)
  right : ∀ i, Good (revOp h) (d i)
  minors : minorLaw d
  degree : ∀ i j, (d i j).totalDegree ≤ 3
  nz : ∃ z i j, matrixAt d z i j ≠ 0
  cube : ∀ i j, Cubic (fun z => matrixAt d z i j)
  collapse : ∀ z, Module.finrank ℂ (LinearMap.range (first h z)) ≤ 2 →
    ∀ i j, matrixAt d z i j = 0

namespace Obstruction

variable {h : Op} {d : PolyArray}

lemma linear (hd : Obstruction h d) : HasLinear h ∨ HasLinear (revOp h) := by
  obtain ⟨z,i,j,hz⟩ := hd.nz
  apply cubic_factor_choice h (revOp h) d hd.left hd.right hd.minors hd.degree i j
  intro he
  exact hz (by rw [matrixAt, he, map_zero])

lemma seam (hd : Obstruction h d) (j k : I3) : Seam (localSeam d j k) := by
  constructor
  · intro x y
    simp only [localSeam,pairForm_eq,innerSlice]
    apply cubic_sum
    intro b
    apply Cubic.scale
    apply cubic_sum
    intro a
    exact (hd.cube (a,j) (b,k)).scale (x a)
  · intro z y
    change dot y (firstPair z (innerSlice d j k z)) = 0
    have he : firstPair z (innerSlice d j k z) = 0 := by
      funext b
      exact (hd.left (b,k) z).2 j
    rw [he,map_zero]
  · intro z x
    rw [localSeam,pairForm_right]
    have he : lastPair z (innerSlice d j k z) = 0 := by
      funext a
      exact (hd.right (a,j) z).2 k
    rw [he,map_zero]

lemma eval_minor (hd : Obstruction h d) (z : V3) (a b i j : II) :
    matrixAt d z a b * matrixAt d z i j = matrixAt d z i b * matrixAt d z a j := by
  simp only [matrixAt,← map_mul,hd.minors a b i j]

lemma nonzero_diagonal (hd : Obstruction h d) :
    ∃ j k u w, localSeam d j k u w w ≠ 0 := by
  obtain ⟨u,⟨a,j⟩,⟨b,k⟩,h₀⟩ := hd.nz
  refine ⟨j,k,u,?_⟩
  by_contra! he
  have zero (i : I3) : matrixAt d u (i,j) (i,k) = 0 :=
    (pair_units (innerSlice d j k u) i i).symm.trans (he _)
  have e := hd.eval_minor u (a,j) (b,k) (b,j) (a,k)
  rw [zero,zero,zero_mul] at e
  have e' := (mul_eq_zero.mp e).resolve_left h₀
  have hsum := he (unit3 a + unit3 b)
  simp only [localSeam,map_add,LinearMap.add_apply] at hsum
  simp only [pair_units,innerSlice,zero,e',zero_add,add_zero] at hsum
  exact h₀ hsum

theorem doubleLine (hd : Obstruction h d) : DoubleLine h := by
  intro q hq
  obtain ⟨j,k,u,w,hw⟩ := hd.nonzero_diagonal
  have h0 (v : V3) (hv : q v v = 0) : localSeam d j k v = 0 := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simp [localSeam,pairForm_eq,innerSlice,hd.collapse v (hq v hv)]
  have hu : q u u ≠ 0 := by
    intro hq0
    exact hw (by rw [h0 u hq0];rfl)
  exact ⟨u,hu,(hd.seam j k).square q u w hu hw h0⟩

end Obstruction

/-! ## Rank-one identities from generic regularity -/

/-- Two columns annihilated at the same regular label belong to one line. -/
lemma pair_minor {h : Op} (reg : Regular h) {z : V3}
    (hz : Function.Surjective (first h z)) (A B : Mat) (ha : A ∈ opKerQ h) (hb : B ∈ opKerQ h)
    (hA : leftKill z A) (hB : leftKill z B) (i j : II) :
    A i * B j = A j * B i := by
  let L := LinearMap.ker (evalL h z)
  have hl : Module.finrank ℂ L = 1 := by
    have he := (evalL h z).finrank_range_add_finrank_ker
    rw [reg.pairs,reg.evalL_full hz] at he
    exact Nat.add_left_cancel (show 3 + Module.finrank ℂ L = 3+1 from he)
  by_cases hzero : A = 0
  · simp [hzero]
  let u : PairSpace h := ⟨A,ha⟩
  let v : PairSpace h := ⟨B,hb⟩
  have hu : u ∈ L := LinearMap.mem_ker.mpr (funext hA)
  have hv : v ∈ L := LinearMap.mem_ker.mpr (funext hB)
  have hu0 : u ≠ 0 := fun e => hzero (congrArg Subtype.val e)
  have he : Submodule.span ℂ {u} = L := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu)
    · rw [hl,finrank_span_singleton hu0]
  rw [← he,Submodule.mem_span_singleton] at hv
  obtain ⟨c,hc⟩ := hv
  have hb' : B = c • A := (congrArg Subtype.val hc).symm
  rw [hb']
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

/-- Clear the determinant polynomial before passing from a generic pointwise
identity to an identity in the polynomial ring. -/
lemma minor_on_open {h : Op} (reg : Regular h) (d : PolyArray)
    (hl : ∀ j, Good h (fun i => d i j)) (δ : MP) (hδ : δ ≠ 0)
    (hs : ∀ z, eval z δ ≠ 0 → Function.Surjective (first h z)) :
    minorLaw d := by
  intro a b i j
  apply mul_left_cancel₀ hδ
  apply MvPolynomial.funext
  intro z
  simp only [map_mul]
  by_cases hn : eval z δ = 0
  · rw [hn,zero_mul,zero_mul]
  obtain ⟨ha,hA⟩ := hl b z
  obtain ⟨hb,hB⟩ := hl j z
  exact congrArg (eval z δ * ·) (pair_minor reg (hs z hn) _ _ ha hb hA hB a i)

end

end PU2.PeriodicFive
