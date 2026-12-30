module

public import PU2.QutritRankUpper

@[expose] public section


/-!
# The rank (2,1) square witness

The horizontal operator is the Gram sum of two integral covectors. Two different
product paths through its kernel have complementary supports on letter 2. This
makes every vertical bond of a stack of alternating paths vanish.
-/

namespace PU2

open scoped Matrix ComplexOrder

/-- A rank calculation for a Gram sum via its analysis map. -/
lemma rank_gram_of_surjective {d m : ℕ} (r : Fin m → TwoQudit d)
    (hs : ∀ y : Fin m → ℂ, ∃ x : TwoQudit d, ∀ i, star (r i) ⬝ᵥ x = y i) :
    Module.finrank ℂ (rowSpaceQ (sumRankOneOpQ r)) = m := by
  let A : Matrix (Fin m) (Fin d × Fin d) ℂ := Matrix.of fun i p => star (r i p)
  have hk : LinearMap.ker A.mulVecLin = opKerQ (sumRankOneOpQ r) := by
    ext x
    rw [LinearMap.mem_ker, mem_opKerQ_sumRankOneOpQ_iff, funext_iff]
    rfl
  have hr : LinearMap.range A.mulVecLin = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    obtain ⟨x,hx⟩ := hs y
    exact ⟨x, funext hx⟩
  have he := A.mulVecLin.finrank_range_add_finrank_ker
  rw [hk, hr, finrank_top] at he
  simp only [Module.finrank_pi, Fintype.card_fin, Fintype.card_prod] at he
  apply Nat.add_left_cancel (n := Module.finrank ℂ (opKerQ (sumRankOneOpQ r)))
  rw [finrank_opKerQ_add_rowSpaceQ, add_comm _ m]
  exact he.symm

/-- Local application to a product of nonidentical site vectors. -/
lemma product_edge_of_pair {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {h : TwoQuditOp d} {x : V → Qudit d} {u v : V} (hne : u ≠ v)
    (hpair : tensorVecQ (x u) (x v) ∈ opKerQ h) :
    applyTwoSiteQ h u v (prodStateQ x) = 0 := by
  rw [applyTwoSiteQ_eq_zero_iff h hne]
  intro t
  rw [sliceQ_prodStateQ x hne t]
  exact (opKerQ h).smul_mem _ hpair

namespace Record18

abbrev Letter := Fin 3
abbrev Triple := Letter → ℤ

/-- Row-major order. The two physical sites are read left to right. -/
def horizZ (k : Fin 2) (i j : Letter) : ℤ :=
  if k = 0 then
    (![![12,12,0], ![0,0,12], ![10,-8,-25]] : Letter → Triple) i j
  else
    (![![0,0,0], ![-30,6,0], ![-125,-20,150]] : Letter → Triple) i j

def horiz (k : Fin 2) : TwoQudit 3 := fun p => (horizZ k p.1 p.2 : ℂ)

def vert (_ : Fin 1) : TwoQudit 3 := fun p => if p = (2,2) then 1 else 0

def hH : TwoQuditOp 3 := sumRankOneOpQ horiz
def hV : TwoQuditOp 3 := sumRankOneOpQ vert

theorem hH_psd : hH.PosSemidef := posSemidef_sumRankOneOpQ horiz
theorem hV_psd : hV.PosSemidef := posSemidef_sumRankOneOpQ vert

theorem dot0 (v : TwoQudit 3) :
    star (horiz 0) ⬝ᵥ v =
    12*v (0,0) + 12*v (0,1) + 12*v (1,2) + 10*v (2,0) - 8*v (2,1) - 25*v (2,2) := by
  norm_num [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, horiz, horizZ]
  ring

theorem dot1 (v : TwoQudit 3) :
    star (horiz 1) ⬝ᵥ v =
    -30*v (1,0) + 6*v (1,1) - 125*v (2,0) - 20*v (2,1) + 150*v (2,2) := by
  norm_num [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, horiz, horizZ]
  ring

lemma dotV (i : Fin 1) (v : TwoQudit 3) : star (vert i) ⬝ᵥ v = v (2,2) := by
  simp [dotProduct, vert]

theorem memH (v : TwoQudit 3) :
    v ∈ opKerQ hH ↔
      12*v (0,0) + 12*v (0,1) + 12*v (1,2) + 10*v (2,0) - 8*v (2,1) - 25*v (2,2) = 0 ∧
      -30*v (1,0) + 6*v (1,1) - 125*v (2,0) - 20*v (2,1) + 150*v (2,2) = 0 := by
  rw [hH, mem_opKerQ_sumRankOneOpQ_iff, Fin.forall_fin_two, dot0, dot1]

theorem memV (v : TwoQudit 3) : v ∈ opKerQ hV ↔ v (2,2) = 0 := by
  simp [hV, mem_opKerQ_sumRankOneOpQ_iff, dotV]

theorem rankH : Module.finrank ℂ (rowSpaceQ hH) = 2 := by
  apply rank_gram_of_surjective horiz
  intro y
  refine ⟨fun p => if p = (0,0) then y 0 / 12 else if p = (1,1) then y 1 / 6 else 0, ?_⟩
  rw [Fin.forall_fin_two, dot0, dot1]
  norm_num
  constructor <;> ring

theorem rankV : Module.finrank ℂ (rowSpaceQ hV) = 1 := by
  apply rank_gram_of_surjective vert
  intro y
  refine ⟨fun _ => y 0, fun i => ?_⟩
  rw [dotV, Subsingleton.elim i 0]

theorem hH_ne : hH ≠ 0 := by
  intro he
  have h := (memH (fun _ => 1)).mp (by simp [he, opKerQ])
  norm_num at h

theorem hV_ne : hV ≠ 0 := by
  intro he
  have h := (memV (fun _ => 1)).mp (by simp [he, opKerQ])
  exact one_ne_zero h

/-- The first horizontal path. Site 1 repeats at site 10. -/
def pathA : Fin 17 → Triple :=
  ![![1,-4,0], ![2,10,3], ![0,1,0], ![1,5,0], ![5,25,-6],
    ![1,0,0], ![5,-5,12], ![5,-5,3], ![2,-5,0], ![5,25,12],
    ![2,10,3], ![0,1,0], ![1,5,0], ![5,25,-6], ![1,0,0],
    ![1,-1,0], ![1,5,6]]

/-- The second horizontal path. -/
def pathB : Fin 17 → Triple :=
  ![![10,10,-3], ![8,-5,0], ![5,25,48], ![-7,5,-6], ![1,-4,0],
    ![2,10,3], ![0,1,0], ![1,5,0], ![5,25,-6], ![1,0,0],
    ![1,-1,0], ![1,5,6], ![25,-10,24], ![1,-5,0], ![5,25,6],
    ![-7,370,-24], ![1,3,0]]

def localVec (x : Triple) : Qudit 3 := fun i => (x i : ℂ)

/-- Two computations in the integers, to avoid a separate normalization over
the complex numbers for each of the 32 horizontal pairs. -/
def val0 (x y : Triple) : ℤ :=
  12*(x 0*y 0) + 12*(x 0*y 1) + 12*(x 1*y 2) + 10*(x 2*y 0)
    - 8*(x 2*y 1) - 25*(x 2*y 2)

def val1 (x y : Triple) : ℤ :=
  -30*(x 1*y 0) + 6*(x 1*y 1) - 125*(x 2*y 0) - 20*(x 2*y 1) + 150*(x 2*y 2)

lemma pairH (x y : Triple) (e : val0 x y = 0 ∧ val1 x y = 0) :
    tensorVecQ (localVec x) (localVec y) ∈ opKerQ hH := by
  rw [memH]
  simp only [tensorVecQ, localVec]
  have h := e.1
  have k := e.2
  unfold val0 at h
  unfold val1 at k
  exact ⟨by exact_mod_cast h, by exact_mod_cast k⟩

lemma pairV (x y : Triple) (e : x 2 * y 2 = 0) :
    tensorVecQ (localVec x) (localVec y) ∈ opKerQ hV := by
  rw [memV]
  simp only [tensorVecQ, localVec]
  exact_mod_cast e

lemma site_nonzero (x : Triple) (e : x 0 ≠ 0 ∨ x 1 ≠ 0) : localVec x ≠ 0 := by
  intro he
  rcases e with h|h
  · exact (Int.cast_ne_zero.mpr h : (x 0 : ℂ) ≠ 0) (congrFun he 0)
  · exact (Int.cast_ne_zero.mpr h : (x 1 : ℂ) ≠ 0) (congrFun he 1)

set_option maxRecDepth 6000 in
lemma path_nonzero : ∀ j : Fin 17,
    (pathA j 0 ≠ 0 ∨ pathA j 1 ≠ 0) ∧ (pathB j 0 ≠ 0 ∨ pathB j 1 ≠ 0) := by
  decide

set_option maxRecDepth 6000 in
lemma complementary : ∀ j : Fin 17, pathA j 2 * pathB j 2 = 0 := by
  decide

set_option maxRecDepth 6000 in
lemma stepA : ∀ i : Fin 16,
    val0 (pathA i.castSucc) (pathA i.succ) = 0 ∧ val1 (pathA i.castSucc) (pathA i.succ) = 0 := by
  decide

set_option maxRecDepth 6000 in
lemma stepB : ∀ i : Fin 16,
    val0 (pathB i.castSucc) (pathB i.succ) = 0 ∧ val1 (pathB i.castSucc) (pathB i.succ) = 0 := by
  decide

def squareVec (p : Fin 17 × Fin 17) : Qudit 3 :=
  if p.1.val % 2 = 0 then localVec (pathA p.2) else localVec (pathB p.2)

lemma squareVec_ne (p : Fin 17 × Fin 17) : squareVec p ≠ 0 := by
  unfold squareVec
  split
  · exact site_nonzero _ (path_nonzero _).1
  · exact site_nonzero _ (path_nonzero _).2

theorem square17 : IsFF2DOpenQ hH hV 17 := by
  refine ⟨prodStateQ squareVec, prodStateQ_ne_zero squareVec_ne, ?_, ?_⟩
  · intro r c hc
    apply product_edge_of_pair
    · intro he
      have := congrArg (fun x : Fin 17 × Fin 17 => x.2.val) he
      simp at this
    · let i : Fin 16 := ⟨c.val, by omega⟩
      simp only [squareVec]
      split
      · exact pairH _ _ (stepA i)
      · exact pairH _ _ (stepB i)
  · intro r c hr
    apply product_edge_of_pair
    · intro he
      have := congrArg (fun x : Fin 17 × Fin 17 => x.1.val) he
      simp at this
    · simp only [squareVec]
      by_cases he : r.val % 2 = 0
      · have hn : (r.val + 1) % 2 ≠ 0 := by omega
        rw [ite_eq_left he, ite_eq_right hn]
        exact pairV _ _ (complementary c)
      · have hn : (r.val + 1) % 2 = 0 := by omega
        rw [ite_eq_right he, ite_eq_left hn]
        exact pairV _ _ ((mul_comm _ _).trans (complementary c))

def cycleIndex (i : ℕ) : Fin 17 := ⟨i % 9 + 1, by omega⟩

lemma cycle_step (i : ℕ) :
    tensorVecQ (localVec (pathA (cycleIndex i))) (localVec (pathA (cycleIndex (i+1))))
      ∈ opKerQ hH := by
  let j : Fin 16 := ⟨i % 9 + 1, by omega⟩
  have hstep := pairH _ _ (stepA j)
  have heq : pathA (cycleIndex (i+1)) = pathA j.succ := by
    by_cases h : i % 9 = 8
    · have h0 : cycleIndex (i+1) = 1 := by
        apply Fin.ext
        simp only [cycleIndex]
        omega
      have h10 : j.succ = 10 := by
        apply Fin.ext
        change i % 9 + 1 + 1 = 10
        omega
      rw [h0, h10]
      rfl
    · congr 1
      apply Fin.ext
      simp only [cycleIndex, j, Fin.val_succ]
      omega
  rw [heq]
  exact hstep

theorem horizontal_all (L : ℕ) : IsFF1DOpenQ hH L := by
  let v : Fin L → Qudit 3 := fun i => localVec (pathA (cycleIndex i.val))
  refine ⟨prodStateQ v, prodStateQ_ne_zero (fun i => site_nonzero _ (path_nonzero _).1), ?_⟩
  intro i hi
  apply product_edge_of_pair
  · intro he
    have := congrArg Fin.val he
    simp at this
  · exact cycle_step i.val

theorem vertical_all : ∀ L : ℕ, IsFF1DOpenQ hV L := by
  apply isFF1DOpenQ_of_tensorSelf_mem (v := localVec ![1,0,0])
  · exact site_nonzero _ (by decide)
  · exact pairV _ _ (by decide)

end Record18

end PU2
