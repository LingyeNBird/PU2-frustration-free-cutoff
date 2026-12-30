module

public import PU2.QutritRank5PeriodicPlane
public import PU2.QutritRank5PeriodicTwist
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section


/-!
# Adjugate of the contraction pencil

We use the unnormalized inverse, with the same determinant on both sides.
All claims include the singular parameters. In particular a two-dimensional
image kills every entry of the adjugate.
-/
namespace PU2.PeriodicFive

noncomputable section

open MvPolynomial

/-- A polynomial with both the total-degree bound and the exact line law. -/
structure Tri (p : MP) : Prop where
  degree : p.totalDegree ≤ 3
  cube : Cubic (fun z : V3 => eval z p)

namespace Tri

variable {p q : MP}

lemma add (a : Tri p) (b : Tri q) : Tri (p+q) := by
  refine ⟨(totalDegree_add _ _).trans (max_le a.degree b.degree),?_⟩
  simp only [map_add]
  exact a.cube.add b.cube

lemma mulC (a : Tri p) (r : ℂ) : Tri (C r * p) := by
  constructor
  · apply (totalDegree_mul _ _).trans
    simpa using a.degree
  · simp only [map_mul,eval_C]
    exact a.cube.scale _

lemma sub (a : Tri p) (b : Tri q) : Tri (p-q) := by
  simpa [sub_eq_add_neg] using a.add (b.mulC (-1))

lemma sum {ι : Type} (s : Finset ι) (f : ι → MP) (h : ∀ i, Tri (f i)) :
    Tri (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨by simp, by simp only [map_zero]; exact cubic_zero⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih

end Tri

def linPoly (l : V3 →ₗ[ℂ] ℂ) : MP := ∑ i, C (l (unit3 i)) * X i

@[simp] lemma eval_linPoly (l : V3 →ₗ[ℂ] ℂ) (z : V3) : eval z (linPoly l) = l z := by
  simp only [linPoly,map_sum,map_mul,eval_C,eval_X]
  exact covector_repr l z

lemma deg_linPoly (l : V3 →ₗ[ℂ] ℂ) : (linPoly l).totalDegree ≤ 1 := by
  have h (s : Finset I3) : (∑ i ∈ s, (C (l (unit3 i)) * X i : MP)).totalDegree ≤ 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp)) ih)
  exact h _

lemma lin_triple (l m n : V3 →ₗ[ℂ] ℂ) :
    Tri (linPoly l * linPoly m * linPoly n) := by
  constructor
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add
      ((totalDegree_mul _ _).trans (Nat.add_le_add (deg_linPoly l) (deg_linPoly m))) (deg_linPoly n))
  · simp only [map_mul,eval_linPoly]
    exact cubic_triple _ _ _

abbrev I4 := Fin 4

def matrixPoly (a : I4 → I4 → V3 →ₗ[ℂ] ℂ) : Matrix I4 I4 MP :=
  Matrix.of fun i j => linPoly (a i j)

lemma tri_adj (a : I4 → I4 → V3 →ₗ[ℂ] ℂ) (i j : I4) :
    Tri ((matrixPoly a).adjugate i j) := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix,Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply,matrixPoly,Matrix.of_apply]
  rw [show (-1 : MP) ^ (j.val + i.val) = C ((-1 : ℂ) ^ (j.val + i.val)) by simp]
  apply Tri.mulC
  repeat' first | apply Tri.add | apply Tri.sub | exact lin_triple _ _ _

variable {h : Op}

namespace Regular

variable (r : Regular h)

def b3 : Module.Basis I4 ℂ (TripleSpace h) :=
  Module.finBasisOfFinrankEq ℂ (TripleSpace h) r.triples

def b2 : Module.Basis I4 ℂ (PairSpace h) :=
  Module.finBasisOfFinrankEq ℂ (PairSpace h) r.pairs

def entry (i j : I4) : V3 →ₗ[ℂ] ℂ :=
  (r.b2.coord i).comp ((firstLin h).flip (r.b3 j))

def mat (z : V3) := LinearMap.toMatrix r.b3 r.b2 (first h z)

def poly : Matrix I4 I4 MP := matrixPoly r.entry

lemma mat_eval (z : V3) : (eval z).mapMatrix r.poly = r.mat z := by
  ext i j
  change eval z (linPoly (r.entry i j)) = _
  rw [eval_linPoly,mat,LinearMap.toMatrix_apply]
  rfl

def δ : MP := r.poly.det

lemma eval_δ (z : V3) : eval z r.δ = (r.mat z).det := by
  rw [δ,RingHom.map_det,r.mat_eval]

def adj (z : V3) : PairSpace h →ₗ[ℂ] TripleSpace h :=
  Matrix.toLin r.b2 r.b3 (r.mat z).adjugate

lemma from_mat (z : V3) : Matrix.toLin r.b3 r.b2 (r.mat z) = first h z :=
  Matrix.toLin_toMatrix _ _ _

lemma adj_right (z : V3) (M : PairSpace h) :
    first h z (r.adj z M) = eval z r.δ • M := by
  rw [← r.from_mat,adj,← Matrix.toLin_mul_apply,Matrix.mul_adjugate,
    map_smul,Matrix.toLin_one,LinearMap.smul_apply,LinearMap.id_apply,r.eval_δ]

lemma adj_left (z : V3) (Φ : TripleSpace h) :
    r.adj z (first h z Φ) = eval z r.δ • Φ := by
  rw [← r.from_mat,adj,← Matrix.toLin_mul_apply,Matrix.adjugate_mul,
    map_smul,Matrix.toLin_one,LinearMap.smul_apply,LinearMap.id_apply,r.eval_δ]

lemma good_of_det (z : V3) (hz : eval z r.δ ≠ 0) : Function.Surjective (first h z) := by
  intro M
  refine ⟨(eval z r.δ)⁻¹ • r.adj z M,?_⟩
  rw [map_smul,adj_right,inv_smul_smul₀ hz]

lemma det_of_good (z : V3) (hz : Function.Bijective (first h z)) :
    eval z r.δ ≠ 0 := by
  let inv := (LinearEquiv.ofBijective (first h z) hz).symm.toLinearMap
  have he : inv.comp (first h z) = LinearMap.id :=
    LinearMap.ext (LinearEquiv.ofBijective (first h z) hz).symm_apply_apply
  have hinv : LinearMap.toMatrix r.b2 r.b3 inv * r.mat z = 1 := by
    rw [mat,← LinearMap.toMatrix_comp,he,LinearMap.toMatrix_id]
  have hh := congrArg Matrix.det hinv
  rw [Matrix.det_mul,Matrix.det_one,← r.eval_δ] at hh
  exact right_ne_zero_of_mul (ne_of_eq_of_ne hh one_ne_zero : _ ≠ (0 : ℂ))

lemma det_nonzero : r.δ ≠ 0 := by
  obtain ⟨z,hz,_⟩ := r.reg
  exact fun he => r.det_of_good _ hz (by rw [he,map_zero])

lemma adj_zero (z : V3) (hz : Module.finrank ℂ (LinearMap.range (first h z)) ≤ 2) :
    r.adj z = 0 := by
  have hm : (r.mat z).rank ≤ 2 := by
    rw [Matrix.rank_eq_finrank_range_toLin (r.mat z) r.b2 r.b3,r.from_mat]
    exact hz
  have he : (r.mat z).adjugate = 0 := by
    ext i j
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix,Matrix.zero_apply]
    apply mul_eq_zero_of_right
    by_contra hn
    have hr := ((r.mat z).rank_submatrix_le j.succAbove i.succAbove).trans hm
    rw [Matrix.rank_of_det_ne_zero hn,Fintype.card_fin] at hr
    exact (by decide : ¬ 3 ≤ 2) hr
  rw [adj,he,map_zero]

/-- Each physical output coordinate is a constant linear combination of cofactors. -/
def coeff (M : PairSpace h) (s : Fin 3 → I3) : MP :=
  ∑ i, ∑ j, C ((r.b2.repr M j) * (r.b3 i).val s) * r.poly.adjugate i j

lemma coeff_tri (M : PairSpace h) (s : Fin 3 → I3) : Tri (r.coeff M s) := by
  apply Tri.sum
  intro i
  apply Tri.sum
  intro j
  exact (tri_adj r.entry i j).mulC _

lemma coeff_at (z : V3) (M : PairSpace h) (s : Fin 3 → I3) :
    eval z (r.coeff M s) = (r.adj z M).val s := by
  have ha (i j : I4) : eval z (r.poly.adjugate i j) = (r.mat z).adjugate i j := by
    change ((eval z).mapMatrix r.poly.adjugate) i j = _
    rw [RingHom.map_adjugate,r.mat_eval]
  simp only [coeff,map_sum,map_mul,eval_C,ha,adj,Matrix.toLin_apply,Matrix.mulVec,dotProduct,Submodule.coe_sum,
    Finset.sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Regular

end

end PU2.PeriodicFive
