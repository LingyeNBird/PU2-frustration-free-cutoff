module

public import PU2.QutritRank5PeriodicAdjugate
public import PU2.QutritRank5PeriodicJoin
public import PU2.QutritRank5PeriodicObstruction

@[expose] public section


/-!
# A cubic obstruction from a nonextendible cyclic state

Insert the adjugate into the pair cut, then test the joining bond by
a row of the defining relations. A single test row suffices at every
parameter, chosen using a regular point.
-/
namespace PU2.PeriodicFive

noncomputable section

open MvPolynomial

namespace Cycle

variable {h : Op} (C : Cycle h) (r : Regular h)

def defect (w : Mat) : PolyArray := fun i j =>
  ∑ p : II, MvPolynomial.C (w p) *
    r.coeff (C.pair p.2 j.2 j.1) ![i.1,i.2,p.1]

lemma defect_tri (w : Mat) (i j : II) : Tri (C.defect r w i j) := by
  apply Tri.sum
  intro p
  exact (r.coeff_tri _ _).mulC _

lemma defect_at (w : Mat) (z : V3) (i j : II) :
    matrixAt (C.defect r w) z i j = C.middle (r.adj z) w i j := by
  simp only [matrixAt,defect,map_sum,map_mul,eval_C,r.coeff_at,middle,join]

lemma defect_left (w : Mat) (hw : w ∈ rowSpaceQ h) (j : II) :
    Good h (fun i => C.defect r w i j) := by
  intro z
  have eq : ev (fun i => C.defect r w i j) z = fun i => C.middle (r.adj z) w i j :=
    funext (fun i => C.defect_at r w z i j)
  rw [eq]
  exact ⟨C.middle_left _ _ _,C.kill_left _ z _ (r.adj_right z) w hw j⟩

lemma defect_right (w : Mat) (hw : w ∈ rowSpaceQ h) (i : II) :
    Good (revOp h) (C.defect r w i) := by
  intro z
  have eq : ev (C.defect r w i) z = C.middle (r.adj z) w i :=
    funext (fun j => C.defect_at r w z i j)
  rw [eq]
  exact ⟨C.middle_right _ _ _,C.kill_right _ z _ (r.adj_left z) w hw i⟩

include C r in
theorem obstruction : ∃ d, Obstruction h d := by
  obtain ⟨u,hu,_⟩ := r.reg
  obtain ⟨w,hw,i,j,hij⟩ := C.middle_nz (r.adj u) u _ (r.det_of_good u hu) (r.adj_right u) r.dead
  have hl := C.defect_left r w hw
  refine ⟨C.defect r w,hl,C.defect_right r w hw,
    minor_on_open r _ hl r.δ r.det_nonzero r.good_of_det,
    fun a b => (C.defect_tri r w a b).degree,⟨u,i,j,?_⟩,
    fun a b => (C.defect_tri r w a b).cube,?_⟩
  · rwa [C.defect_at]
  · intro z hz a b
    rw [C.defect_at,r.adj_zero z hz]
    simp [middle,join]

end Cycle

end

end PU2.PeriodicFive
