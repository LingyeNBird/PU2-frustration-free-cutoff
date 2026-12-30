module

public import PU2.QutritRank4SkewH3

@[expose] public section


/-!
# A finite split example with both fourth powers nonzero

The split proof uses fifth powers. The distinction matters even
over the integers. Use the four equations xy, yx, zx − yz and
zz − xz − 2yz − zy + xx + yy. The exact dimensions are
1, 3, 5, 6, 5, 2, 0. One and the same degree-four ground tensor
pairs nontrivially with xxxx and yyyy. The ground tensor below is
checked directly against every slice, independently of the chosen
bases in the dimension calculation.
-/

namespace PU2
namespace QCert
open scoped Matrix BigOperators ComplexOrder

namespace SplitWitness

def R : Rows 4 := readRows [
    [0,1,0,0,0,0,0,0,0],
    [0,0,0,1,0,0,0,0,0],
    [0,0,0,0,0,-1,1,0,0],
    [1,0,-1,0,1,-2,0,-1,1]]

lemma step1 : Step (op R) 0 start := first _

def T2 : Transfer 3 5 := readTransfer [
    [-1,1,1,2,-1],
    [0,0,0,0,0],
    [0,0,0,1,0],
    [0,0,0,0,0],
    [1,0,0,0,0],
    [0,1,0,0,0],
    [0,0,1,0,0],
    [0,0,0,1,0],
    [0,0,0,0,1]]

def free2 : Fin 5 → Coords 3 := ![(1,1),(1,2),(2,0),(2,1),(2,2)]

def Z2 : Coords 3 → Comb 4 1 := readComb [
    [(1,3,0)],
    [(1,1,0)],
    [(1,2,0)],
    [(1,0,0)],
    [],
    [],
    [],
    [],
    []]

lemma step2 : Step (op R) 1 T2 :=
  advance step1 T2 free2 Z2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def T3 : Transfer 5 6 := readTransfer [
    [0,0,0,0,0,0],
    [0,0,0,0,0,0],
    [0,0,0,0,0,0],
    [0,1,0,0,0,0],
    [0,0,1,0,0,0],
    [0,2,0,0,-1,0],
    [1,-1,2,0,1,-1],
    [0,3,-2,0,-2,1],
    [0,0,0,0,0,0],
    [1,0,0,0,0,0],
    [0,1,0,0,0,0],
    [0,0,1,0,0,0],
    [0,0,0,1,0,0],
    [0,0,0,0,1,0],
    [0,0,0,0,0,1]]

def free3 : Fin 6 → Coords 5 := ![(1,4),(2,0),(2,1),(2,2),(2,3),(2,4)]

def Z3 : Coords 5 → Comb 4 3 := readComb [
    [(1,1,1)],
    [(1,1,2)],
    [(1,2,0)],
    [(1,2,1)],
    [(1,2,2)],
    [(1,0,2),(1,3,1)],
    [(1,0,0),(-1,0,2),(1,1,1),(-1,1,2),(-1,2,0),(-2,2,1),(1,2,2),(1,3,0),(1,3,1)],
    [(-1,1,1),(1,1,2),(1,2,0),(2,2,1),(-1,2,2),(-1,3,0)],
    [(1,0,2)],
    [],
    [],
    [],
    [],
    [],
    []]

lemma step3 : Step (op R) 2 T3 :=
  advance step2 T3 free3 Z3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def T4 : Transfer 6 5 := readTransfer [
    [0,0,0,0,0],
    [0,0,0,0,0],
    [0,-2,0,-1,1],
    [0,-2,0,-1,1],
    [0,0,0,0,0],
    [0,-4,0,-2,2],
    [1,-5,0,-3,2],
    [0,0,0,0,0],
    [0,0,0,0,0],
    [1,4,1,0,-2],
    [0,0,0,1,0],
    [1,0,0,0,0],
    [0,-4,0,-2,2],
    [0,0,0,1,0],
    [0,1,0,0,0],
    [0,0,1,0,0],
    [0,0,0,2,0],
    [0,0,0,0,1]]

def free4 : Fin 5 → Coords 6 := ![(1,5),(2,2),(2,3),(2,4),(2,5)]

def Z4 : Coords 6 → Comb 4 5 := readComb [
    [(-1,1,0),(1,1,1),(1,1,2)],
    [(1,1,0),(1,2,3)],
    [(7,1,0),(-4,1,2),(-2,2,0),(-4,2,1),(-1,2,3),(4,2,4)],
    [(3,1,0),(-6,2,0),(4,2,2),(3,2,3)],
    [(1,2,3)],
    [(2,1,0),(-1,1,2),(-1,2,0),(-2,2,1),(2,2,4)],
    [(-4,0,4),(17,1,0),(-8,1,2),(-10,2,0),(-16,2,1),(1,2,3),(8,2,4),(4,3,0),(4,3,1)],
    [(1,0,3)],
    [(1,0,4)],
    [(1,0,3),(-2,0,4),(2,3,0),(-1,3,2)],
    [(4,0,3),(-3,1,0),(6,2,0),(-3,2,3),(-4,3,0)],
    [],
    [(2,1,0),(-1,1,2),(-1,2,0),(-2,2,1),(1,2,4)],
    [(1,1,0),(-2,2,0),(1,2,3)],
    [],
    [],
    [],
    []]

lemma step4 : Step (op R) 3 T4 :=
  advance step3 T4 free4 Z4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def T5 : Transfer 5 2 := readTransfer [
    [0,0],
    [0,0],
    [0,0],
    [0,0],
    [0,0],
    [0,-1],
    [0,1],
    [1,0],
    [0,0],
    [0,2],
    [0,0],
    [0,2],
    [0,2],
    [0,0],
    [0,5]]

def free5 : Fin 2 → Coords 5 := ![(1,2),(2,4)]

def Z5 : Coords 5 → Comb 4 6 := readComb [
    [(1,1,5)],
    [(1,2,2)],
    [(1,1,0),(1,1,3),(3,1,4),(-2,1,5),(1,2,2)],
    [(1,1,4)],
    [(1,1,0),(3,1,4),(-1,1,5),(5,2,2)],
    [(9,1,0),(14,1,4),(-9,1,5),(-3,2,0),(23,2,2),(1,2,4),(-7,2,5),(5,3,0),(-5,3,1),(-5,3,2)],
    [(1,1,0),(-4,1,4),(-1,1,5),(3,2,0),(7,2,2),(4,2,4),(-3,2,5),(-5,3,2)],
    [],
    [(2,1,4),(-1,2,4),(-1,3,1)],
    [(5,0,2),(2,1,0),(2,1,4),(-2,1,5),(6,2,0),(14,2,2),(3,2,4),(-6,2,5),(-5,3,1),(-10,3,2)],
    [(1,1,0),(3,1,4),(-1,1,5),(5,2,2),(-2,2,5)],
    [(-1,1,0),(-11,1,4),(1,1,5),(2,2,0),(3,2,2),(6,2,4),(-2,2,5)],
    [(9,1,0),(10,1,3),(59,1,4),(-19,1,5),(-8,2,0),(-27,2,2),(-10,2,3),(-24,2,4),(18,2,5)],
    [(2,1,4),(-1,2,4)],
    []]

lemma step5 : Step (op R) 4 T5 :=
  advance step4 T5 free5 Z5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def T6 : Transfer 2 0 := readTransfer []

def free6 : Fin 0 → Coords 2 := ![]

def Z6 : Coords 2 → Comb 4 5 := readComb [
    [(1,1,2)],
    [(-1,1,0)],
    [(-4,1,0),(2,2,0),(-2,2,2),(-2,3,0),(1,3,2)],
    [(2,2,0),(-1,3,0)],
    [(-2,1,0),(-1,2,2)],
    [(1,2,0)]]

lemma step6 : Step (op R) 5 T6 :=
  advance step5 T6 free6 Z6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : Profile (op R) [1,3,5,6,5,2,0] := by
  intro i
  change Fin 7 at i
  fin_cases i
  · exact degree_zero _
  · exact degree_one _
  · exact step2.dim
  · exact step3.dim
  · exact step4.dim
  · exact step5.dim
  · exact step6.dim

lemma kernel : Module.finrank ℂ (opKerQ (op R)) = 5 := step2.dimK

lemma cubic : Module.finrank ℂ (GroundSpace1DOpenQ (op R) 3) = 6 := step3.dim

lemma survives : IsFF1DOpenQ (op R) 5 := step5.ff (by decide)

lemma dies : ¬ IsFF1DOpenQ (op R) 6 := step6.dies

end SplitWitness

namespace SplitWitness

def entries : List ℤ := [
    1,0,2,0,0,0,0,2,3,
    0,0,0,0,0,0,0,0,0,
    0,0,0,0,-2,-1,-1,0,0,
    0,0,0,0,0,0,0,0,0,
    0,0,0,0,-1,0,0,0,1,
    0,0,1,0,0,0,0,1,2,
    0,0,1,0,0,0,0,1,2,
    0,0,0,0,-2,-1,-1,0,0,
    -1,0,0,0,-3,-2,-2,0,0]

def coord (a b c d : Fin 3) : ℤ :=
  entries.getD (27 * a.val + 9 * b.val + 3 * c.val + d.val) 0

def quartic : QState 3 (Fin 4) := fun s => (coord (s 0) (s 1) (s 2) (s 3) : ℂ)

abbrev Vanish (M : Fin 3 → Fin 3 → ℤ) :=
  ∀ r : Fin 4, sumFin 3 (fun i => sumFin 3 (fun j => R r (i,j) * M i j)) = 0

lemma left : ∀ c d, Vanish (fun i j => coord i j c d) := by decide +kernel
lemma middle : ∀ a d, Vanish (fun i j => coord a i j d) := by decide +kernel
lemma right : ∀ a b, Vanish (fun i j => coord a b i j) := by decide +kernel

lemma cut {M : Fin 3 → Fin 3 → ℤ} (hM : Vanish M) :
    (fun p : Fin 3 × Fin 3 => (M p.1 p.2 : ℂ)) ∈ opKerQ (op R) := by
  rw [cuts]
  intro r
  have he := congrArg (fun t : ℤ => (t : ℂ)) (hM r)
  simpa only [row,dotProduct,Fintype.sum_prod_type,sum_cast,Int.cast_mul,Int.cast_zero] using he

theorem ground : quartic ∈ GroundSpace1DOpenQ (op R) 4 := by
  apply QEnd.gs_of_support
  intro j hj
  rw [QEnd.support,Submodule.span_le]
  rintro _ ⟨s,rfl⟩
  change QEnd.atPair j s quartic ∈ opKerQ (op R)
  have hl : j ≤ 2 := by omega
  interval_cases j
  · have he : QEnd.atPair 0 s quartic =
        fun p => (coord p.1 p.2 (s 2) (s 3) : ℂ) := by
      funext p
      simp [QEnd.atPair,quartic]
    rw [he]
    have hh := @cut (fun i j => coord i j (s 2) (s 3)) (left (s 2) (s 3))
    exact hh
  · have he : QEnd.atPair 1 s quartic =
        fun p => (coord (s 0) p.1 p.2 (s 3) : ℂ) := by
      funext p
      simp [QEnd.atPair,quartic]
    rw [he]
    have hh := @cut (fun i j => coord (s 0) i j (s 3)) (middle (s 0) (s 3))
    exact hh
  · have he : QEnd.atPair 2 s quartic =
        fun p => (coord (s 0) (s 1) p.1 p.2 : ℂ) := by
      funext p
      simp [QEnd.atPair,quartic]
    rw [he]
    have hh := @cut (fun i j => coord (s 0) (s 1) i j) (right (s 0) (s 1))
    exact hh

theorem fourth_powers :
    quartic (fun _ => 0) = 1 ∧ quartic (fun _ => 1) = -1 := by
  change ((1 : ℤ) : ℂ) = 1 ∧ ((-1 : ℤ) : ℂ) = -1
  simp

lemma alternating : ∃ r ∈ rowSpaceQ (op R), r ≠ 0 ∧ ∀ i j, r (i,j) = -r (j,i) := by
  refine ⟨row R 0 - row R 1,Submodule.sub_mem _ (row_mem _ _) (row_mem _ _),?_,?_⟩
  · intro he
    have h := congrFun he (0,1)
    change ((1 : ℤ) : ℂ) - ((0 : ℤ) : ℂ) = 0 at h
    simp at h
  · intro i j
    have hh : ∀ i j, R 0 (i,j) - R 1 (i,j) = -(R 0 (j,i) - R 1 (j,i)) := by decide
    simpa only [Pi.sub_apply,row,Int.cast_sub,Int.cast_neg] using
      congrArg (fun t : ℤ => (t : ℂ)) (hh i j)

end SplitWitness
end QCert

open scoped ComplexOrder

theorem qutrit_rank_four_split_quartic_witness :
    ∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (opKerQ h) = 5 ∧
      (∃ r ∈ rowSpaceQ h, r ≠ 0 ∧ ∀ i j, r (i,j) = -r (j,i)) ∧
      QCert.Profile h [1,3,5,6,5,2,0] ∧ IsFF1DOpenQ h 5 ∧ ¬ IsFF1DOpenQ h 6 ∧
      ∃ ψ ∈ GroundSpace1DOpenQ h 4, ψ (fun _ => 0) = 1 ∧ ψ (fun _ => 1) = -1 := by
  open QCert.SplitWitness in
    exact ⟨_,QCert.psd R,kernel,alternating,profile,survives,dies,quartic,ground,fourth_powers⟩

end PU2
