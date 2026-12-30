module

public import PU2.QutritRank4CertificateCore

@[expose] public section


/-!
# Small integer tests for the extension matrix

The input specifies integral columns of the next basis, their distinguished
coordinates and a sparse row combination for each pivot. We prove three
claims over the complex numbers from the corresponding integer checks.

* Each column solves the extension equations.
* The distinguished coordinates form a nonsingular diagonal submatrix.
* A solution vanishing at the distinguished coordinates is zero.

The row combinations can have independent nonzero scale factors. This
avoids divisions in all the concrete data, even in the final degree when
the set of distinguished coordinates is empty.
-/

namespace PU2
namespace QCert
open scoped Matrix BigOperators

abbrev Comb (m a : ℕ) := List (ℤ × Fin m × Fin a)

variable {m n a b c : ℕ}

/-- Data entry convention for the three-by-three rows, in lexicographic order. -/
def readRows (v : List (List ℤ)) : Rows m :=
  fun r p => (v.getD r.val []).getD (p.1.val * 3 + p.2.val) 0

/-- The outer index is a pair (last-site letter, index in the preceding basis). -/
def readTransfer (v : List (List ℤ)) : Transfer a b :=
  fun p s => (v.getD (p.1.val * a + p.2.val) []).getD s.val 0

def readComb (v : List (Comb m a)) : Coords b → Comb m a :=
  fun p => v.getD (p.1.val * b + p.2.val) []

def combine (R : Rows m) (P : Transfer a b) : Comb m a → Coords b → ℤ
  | [], _ => 0
  | t :: ts, q => t.1 * bond R P t.2 q + combine R P ts q

/-- The tests use only addition, multiplication and comparisons on integers. -/
abbrev Orthogonal (R : Rows m) (P : Transfer a b) (Q : Transfer b c) : Prop :=
  ∀ r : Fin m, ∀ k : Fin a, ∀ s : Fin c,
    sumFin 3 (fun j => sumFin b (fun l => bond R P (r,k) (j,l) * Q (j,l) s)) = 0

abbrev Diagonal (Q : Transfer b c) (free : Fin c → Coords b) : Prop :=
  ∀ s, Q (free s) s ≠ 0 ∧ ∀ t, t ≠ s → Q (free s) t = 0

abbrev IsFree (free : Fin c → Coords b) (p : Coords b) : Prop :=
  ∃ s, free s = p

abbrev PivotAt (R : Rows m) (P : Transfer a b) (free : Fin c → Coords b)
    (Z : Coords b → Comb m a) (p : Coords b) : Prop :=
  IsFree free p ∨
    (combine R P (Z p) p ≠ 0 ∧
     ∀ j : Fin 3, ∀ l : Fin b, combine R P (Z p) (j,l) = 0 ∨ (j,l) = p ∨ IsFree free (j,l))

abbrev Pivots (R : Rows m) (P : Transfer a b) (free : Fin c → Coords b)
    (Z : Coords b → Comb m a) : Prop :=
  ∀ i : Fin 3, ∀ l : Fin b, PivotAt R P free Z (i,l)

variable {R : Rows m} {P : Transfer a b} {Q : Transfer b c}
    {free : Fin c → Coords b} {Z : Coords b → Comb m a}

lemma orthogonal_matrix (ho : Orthogonal R P Q) :
    castMat (bond R P) * castMat Q = 0 := by
  ext ⟨r,k⟩ s
  have he := congrArg (Int.cast : ℤ → ℂ) (ho r k s)
  simp only [sum_cast,Int.cast_mul,Int.cast_zero] at he
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  exact he

lemma orthogonal_mul (ho : Orthogonal R P Q) (v : Qudit c) :
    castMat (bond R P) *ᵥ (castMat Q *ᵥ v) = 0 := by
  rw [Matrix.mulVec_mulVec,orthogonal_matrix ho,Matrix.zero_mulVec]

lemma diag_ne (hd : Diagonal Q free) (s : Fin c) : castMat Q (free s) s ≠ 0 := by
  rw [castMat_apply,Ne,Int.cast_eq_zero]
  exact (hd s).1

lemma diag_eval (hd : Diagonal Q free) (s : Fin c) (v : Qudit c) :
    (castMat Q *ᵥ v) (free s) = castMat Q (free s) s * v s := by
  change (∑ t, castMat Q (free s) t * v t) = _
  rw [Finset.sum_eq_single s]
  · intro t _ hne
    rw [castMat_apply,(hd s).2 t hne,Int.cast_zero,zero_mul]
  · simp

lemma diag_injective (hd : Diagonal Q free) : Function.Injective (castMat Q).mulVecLin := by
  intro u v he
  funext s
  have hh : (castMat Q *ᵥ u) (free s) = (castMat Q *ᵥ v) (free s) := congrFun he _
  rw [diag_eval hd,diag_eval hd] at hh
  exact mul_left_cancel₀ (diag_ne hd s) hh

/-- A sparse row operation on the extension equations also holds on every
solution. The coefficients are exact signed integers. -/
lemma combined_dot {x : Coords b → ℂ} (hx : castMat (bond R P) *ᵥ x = 0)
    (ts : Comb m a) : ∑ q, (combine R P ts q : ℂ) * x q = 0 := by
  induction ts with
  | nil => simp [combine]
  | cons t ts ih =>
    have hh : ∑ q, (bond R P t.2 q : ℂ) * x q = 0 := congrFun hx t.2
    simp only [combine,Int.cast_add,Int.cast_mul,add_mul,mul_assoc,Finset.sum_add_distrib,
      ← Finset.mul_sum,hh,ih,mul_zero,add_zero]

lemma zero_at_pivot (p : Coords b) (hp : PivotAt R P free Z p)
    {x : Coords b → ℂ} (hx : castMat (bond R P) *ᵥ x = 0)
    (hz : ∀ s, x (free s) = 0) : x p = 0 := by
  rcases hp with ⟨s,rfl⟩ | ⟨hn,hp⟩
  · exact hz s
  have he := combined_dot hx (Z p)
  rw [Finset.sum_eq_single p] at he
  · have hn' : (combine R P (Z p) p : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    exact (mul_eq_zero.mp he).resolve_left hn'
  · rintro ⟨j,l⟩ _ hne
    rcases hp j l with h | h | ⟨s,h⟩
    · rw [h,Int.cast_zero,zero_mul]
    · exact (hne h).elim
    · rw [← h,hz,mul_zero]
  · simp

lemma solution_zero (hp : Pivots R P free Z) {x : Coords b → ℂ}
    (hx : castMat (bond R P) *ᵥ x = 0) (hz : ∀ s, x (free s) = 0) : x = 0 := by
  funext ⟨j,l⟩
  exact zero_at_pivot _ (hp j l) hx hz

lemma solution_unique (hp : Pivots R P free Z) {x y : Coords b → ℂ}
    (hx : castMat (bond R P) *ᵥ x = 0) (hy : castMat (bond R P) *ᵥ y = 0)
    (he : ∀ s, x (free s) = y (free s)) : x = y := by
  apply sub_eq_zero.mp
  apply solution_zero hp
  · rw [Matrix.mulVec_sub,hx,hy,sub_zero]
  · intro s
    rw [Pi.sub_apply,he,sub_self]

lemma solution_spanned (ho : Orthogonal R P Q) (hd : Diagonal Q free)
    (hp : Pivots R P free Z) (x : Coords b → ℂ) (hx : castMat (bond R P) *ᵥ x = 0) :
    ∃ v, castMat Q *ᵥ v = x := by
  refine ⟨fun s => x (free s) / castMat Q (free s) s,?_⟩
  apply solution_unique hp (orthogonal_mul ho _) hx
  intro s
  rw [diag_eval hd,mul_div_cancel₀ _ (diag_ne hd s)]

theorem exact_of_checks (ho : Orthogonal R P Q) (hd : Diagonal Q free)
    (hp : Pivots R P free Z) : Exact R P Q :=
  ⟨orthogonal_mul ho,diag_injective hd,solution_spanned ho hd hp⟩

theorem advance (hs : Step (op R) n P) (Q : Transfer b c)
    (free : Fin c → Coords b) (Z : Coords b → Comb m a)
    (ho : Orthogonal R P Q) (hd : Diagonal Q free)
    (hp : Pivots R P free Z) : Step (op R) (n+1) Q :=
  hs.extend (exact_of_checks ho hd hp)

/-- A certificate for the entire Hilbert function at the listed degrees. -/
def Profile (h : TwoQuditOp 3) (v : List ℕ) : Prop :=
  ∀ i : Fin v.length, Module.finrank ℂ (GroundSpace1DOpenQ h i.val) = v.get i

lemma degree_zero (h : TwoQuditOp 3) : Module.finrank ℂ (GroundSpace1DOpenQ h 0) = 1 := by
  rw [← (zeroEquiv h).finrank_eq,Module.finrank_fin_fun]

lemma degree_one (h : TwoQuditOp 3) : Module.finrank ℂ (GroundSpace1DOpenQ h 1) = 3 :=
  (first h).dim

lemma profile_apply {h : TwoQuditOp 3} {v : List ℕ} (hp : Profile h v) (i : ℕ)
    (hi : i < v.length) : Module.finrank ℂ (GroundSpace1DOpenQ h i) = v[i] :=
  hp ⟨i,hi⟩

lemma profile_quadAlg {h : TwoQuditOp 3} {v : List ℕ} (hp : Profile h v) (i : ℕ)
    (hi : i < v.length) : Module.finrank ℂ (QuadAlg (rowSpaceQ h) i) = v[i] := by
  rw [← finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]
  exact profile_apply hp i hi

lemma profile_kernel {h : TwoQuditOp 3} {v : List ℕ} (hp : Profile h v)
    (hi : 2 < v.length) : Module.finrank ℂ (opKerQ h) = v[2] := by
  rw [← finrank_groundSpace1DOpenQ_two_eq_opKerQ]
  exact profile_apply hp 2 hi

lemma profile_ff {h : TwoQuditOp 3} {v : List ℕ} (hp : Profile h v) (i : ℕ)
    (hi : i < v.length) (hv : 0 < v[i]) : IsFF1DOpenQ h i := by
  rw [isFF1DOpenQ_iff_finrank_pos,profile_apply hp i hi]
  exact hv

lemma profile_dies {h : TwoQuditOp 3} {v : List ℕ} (hp : Profile h v) (i : ℕ)
    (hi : i < v.length) (hv : v[i] = 0) : ¬ IsFF1DOpenQ h i := by
  rw [isFF1DOpenQ_iff_finrank_pos,profile_apply hp i hi,hv]
  exact lt_irrefl _

lemma profile_tail {h : TwoQuditOp 3} {v : List ℕ} (hp : Profile h v) (i : ℕ)
    (hi : i < v.length) (hv : v[i] = 0) {j : ℕ} (hij : i ≤ j) :
    Module.finrank ℂ (GroundSpace1DOpenQ h j) = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro he
  exact profile_dies hp i hi hv (isFF1DOpenQ_mono hij ((isFF1DOpenQ_iff_finrank_pos _ _).mpr he))

end QCert
end PU2

/-! ### A sharp alternating example

The four integer rows are xy − yx, xx, zx − yy and zz − yz.
The full kernel certificate gives the dimensions through degree six.
-/

namespace PU2
namespace QCert
open scoped ComplexOrder

namespace Skew

def R : Rows 4 := readRows [
    [0,1,0,-1,0,0,0,0,0],
    [1,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,0,1,0,0],
    [0,0,0,0,0,-1,0,0,1]]

lemma step1 : Step (op R) 0 start := first _

def T2 : Transfer 3 5 := readTransfer [
    [0,0,0,0,0],
    [1,0,0,0,0],
    [0,1,0,0,0],
    [1,0,0,0,0],
    [0,1,0,0,0],
    [0,0,1,0,0],
    [0,0,0,1,0],
    [0,0,0,0,1],
    [0,0,0,0,1]]

def free2 : Fin 5 → Coords 3 := ![(1,0),(1,1),(1,2),(2,0),(2,2)]

def Z2 : Coords 3 → Comb 4 1 := readComb [
    [(1,1,0)],
    [(-1,0,0)],
    [(1,2,0)],
    [],
    [],
    [],
    [],
    [(-1,3,0)],
    []]

lemma step2 : Step (op R) 1 T2 :=
  advance step1 T2 free2 Z2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def T3 : Transfer 5 5 := readTransfer [
    [0,0,0,0,0],
    [0,0,0,0,0],
    [1,0,0,0,0],
    [0,0,0,0,0],
    [1,0,0,0,0],
    [0,0,0,0,0],
    [1,0,0,0,0],
    [1,0,0,0,0],
    [0,1,0,0,0],
    [0,0,1,0,0],
    [0,0,0,1,0],
    [0,0,0,0,1],
    [0,0,0,0,1],
    [0,0,0,1,0],
    [0,0,0,0,1]]

def free3 : Fin 5 → Coords 5 := ![(1,2),(1,3),(1,4),(2,3),(2,4)]

def Z3 : Coords 5 → Comb 4 3 := readComb [
    [(-1,0,0)],
    [(1,1,2)],
    [(-1,0,2),(-1,2,1),(1,2,2)],
    [(1,0,1),(1,1,2),(1,2,0)],
    [(1,2,2)],
    [(1,0,1),(1,1,2)],
    [(-1,2,1),(1,2,2)],
    [],
    [],
    [],
    [(-1,3,0)],
    [(-1,3,1)],
    [(-1,3,2)],
    [],
    []]

lemma step3 : Step (op R) 2 T3 :=
  advance step2 T3 free3 Z3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def T4 : Transfer 5 3 := readTransfer [
    [0,0,0],
    [0,0,0],
    [0,0,0],
    [0,0,0],
    [0,0,0],
    [0,0,0],
    [0,0,0],
    [0,0,0],
    [1,0,0],
    [0,1,0],
    [0,0,1],
    [0,0,0],
    [0,0,1],
    [0,0,0],
    [0,0,1]]

def free4 : Fin 3 → Coords 5 := ![(1,3),(1,4),(2,4)]

def Z4 : Coords 5 → Comb 4 5 := readComb [
    [(-1,0,1)],
    [(-1,0,3)],
    [(-1,0,1),(1,0,2),(-1,0,4)],
    [(1,2,0)],
    [(-1,0,1),(1,0,2),(1,2,1)],
    [(-1,0,1),(1,0,2)],
    [(1,2,0),(-1,2,3)],
    [(-1,0,1),(1,0,2),(1,2,1),(-1,2,4)],
    [],
    [],
    [(-1,3,1)],
    [(1,3,0),(-1,3,3)],
    [(-1,3,4)],
    [(1,3,0)],
    []]

lemma step4 : Step (op R) 3 T4 :=
  advance step3 T4 free4 Z4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def T5 : Transfer 3 1 := readTransfer [
    [0],
    [0],
    [0],
    [0],
    [0],
    [1],
    [0],
    [0],
    [0]]

def free5 : Fin 1 → Coords 3 := ![(1,2)]

def Z5 : Coords 3 → Comb 4 5 := readComb [
    [(-1,0,3)],
    [(-1,0,4)],
    [(1,2,0)],
    [(-1,2,3)],
    [(1,2,0),(-1,2,4)],
    [],
    [(-1,3,3)],
    [(1,3,0),(-1,3,4)],
    [(1,3,0)]]

lemma step5 : Step (op R) 4 T5 :=
  advance step4 T5 free5 Z5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def T6 : Transfer 1 0 := readTransfer []

def free6 : Fin 0 → Coords 1 := ![]

def Z6 : Coords 1 → Comb 4 3 := readComb [
    [(-1,0,2)],
    [(-1,2,2)],
    [(-1,3,2)]]

lemma step6 : Step (op R) 5 T6 :=
  advance step5 T6 free6 Z6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : Profile (op R) [1,3,5,5,3,1,0] := by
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

lemma cubic : Module.finrank ℂ (GroundSpace1DOpenQ (op R) 3) = 5 := step3.dim

lemma survives : IsFF1DOpenQ (op R) 5 := step5.ff (by decide)

lemma dies : ¬ IsFF1DOpenQ (op R) 6 := step6.dies

end Skew

namespace Skew

theorem alternating : ∃ r ∈ rowSpaceQ (op R), r ≠ 0 ∧
    ∀ i j, r (i,j) = -r (j,i) := by
  refine ⟨row R 0,row_mem _ _,?_,?_⟩
  · intro he
    have h : (1 : ℂ) = 0 := by
      have ht := congrFun he (0,1)
      change ((1 : ℤ) : ℂ) = 0 at ht
      simp at ht
    exact one_ne_zero h
  · intro i j
    have hh : ∀ i j, R 0 (i,j) = -R 0 (j,i) := by decide
    simp only [row,hh i j,Int.cast_neg]

theorem example_six : (op R).PosSemidef ∧ Module.finrank ℂ (opKerQ (op R)) = 5 ∧
    (∃ r ∈ rowSpaceQ (op R), r ≠ 0 ∧ ∀ i j, r (i,j) = -r (j,i)) ∧
    IsFF1DOpenQ (op R) 5 ∧ ¬ IsFF1DOpenQ (op R) 6 :=
  ⟨psd _,kernel,alternating,survives,dies⟩

end Skew
end QCert
end PU2
