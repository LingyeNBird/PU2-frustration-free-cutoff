module

public import PU2.QutritRank3G10ExtraProdChart

@[expose] public section


/-!
# Heights in the additional product chart

A ray with both y and z coordinates nonzero cannot have a predecessor
on a path into the branch. The two product rows would force the
predecessor to be the branch itself.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module QSkew
namespace Additional
variable {F : Type} [Ring F] [Algebra ℂ F] {X Y Z U W A B T J : F}
variable {S : Pair} {E : Axes z} {k l p q r s a b i j : ℂ}

variable (P : ProdForm h z E S)
include P

lemma factor : Factor h E.x E.y := ⟨P.table.sq.base,E.nx,E.ny,P.table.fst⟩

lemma mixed (H : Inbound h E.a v) (hy : ev E.y v ≠ 0) (hz : ev z v ≠ 0) :
    ¬ Starts (revOp h) 1 v := by
  intro hh
  obtain ⟨w,hw,he⟩ := starts_source hh
  have he' := (edge_rev _ _ _).mp he
  have hx := ((factor P).edge he').resolve_right hy
  have ht := (P.table.sq.factor.edge he').resolve_right hz
  exact H.ray_ne he' (ray_of_mem hw (two_cuts_line E.na E.xa E.za E.forms.ac hx ht))

theorem no_two (hs : P.s ≠ 0) : ¬Starts (revOp h) 2 E.a := by
  intro hh
  let a := E.point 0 (-P.s) P.l
  have ha : a ≠ 0 := E.point_ne (Or.inr (Or.inr P.nz))
  have he : tensorVecQ a E.a ∈ opKerQ h := (P.into_a _ _ _).mpr ⟨rfl,by ring⟩
  exact mixed P ((incoming P).step ha he) ((E.point_y 0 (-P.s) P.l).trans_ne (neg_ne_zero.mpr hs))
    ((E.point_z 0 (-P.s) P.l).trans_ne P.nz) ((incoming P).lift ha he hh)

omit P in
def init (E : Axes z) (p q : ℂ) := E.point q (-p) 0
omit P in
def out (E : Axes z) := E.point 0 0 1

lemma start_ne (hs : P.s = 0) : init E P.p P.q ≠ 0 :=
  E.point_ne (Or.inr (Or.inl (neg_ne_zero.mpr (P.p_nonzero hs))))

lemma points : tensorVecQ (init E P.p P.q) (out E) ∈ opKerQ h := by
  rw [init,out,P.edge]
  exact ⟨by ring,by ring,by ring⟩

lemma zero_parameters (hs : P.s = 0) : P.p ≠ 0 ∧ P.q ≠ 0 ∧ P.r ≠ 0 := by
  refine ⟨P.p_nonzero hs,by rw [← hs]; exact P.s_ne_q.symm,?_⟩
  intro hr
  apply no_two_cycle P.table.sq.base.finite (start_ne P hs)
    (show out E ≠ 0 from E.point_ne (Or.inr (Or.inr one_ne_zero))) (points P)
  rw [out,init,P.edge,hs,hr]
  exact ⟨by ring,by ring,by ring⟩

theorem no_four (hs : P.s = 0) : ¬Starts (revOp h) 4 E.a := by
  intro hh
  have hn : out E ≠ 0 := E.point_ne (Or.inr (Or.inr one_ne_zero))
  have ht : tensorVecQ (out E) E.a ∈ opKerQ h :=
    (P.into_a _ _ _).mpr ⟨rfl,by rw [hs]; ring⟩
  have hi := start_ne P hs
  have H := (incoming P).step hn ht
  have J := H.step hi (points P)
  have h₂ := H.lift hi (points P) ((incoming P).lift hn ht hh)
  obtain ⟨v,hv,hw,he⟩ := starts_next h₂
  have h₁ := (edge_rev _ _ _).mp he
  have hy : ev E.y (init E P.p P.q) ≠ 0 := by
    rw [init,E.point_y]
    exact neg_ne_zero.mpr (P.p_nonzero hs)
  have hx := ((factor P).edge h₁).resolve_right hy
  have hz : ev z v ≠ 0 := fun hz =>
    J.ray_ne h₁ (ray_of_mem hv (two_cuts_line E.na E.xa E.za E.forms.ac hx hz))
  have hy' : ev E.y v ≠ 0 := by
    intro hy'
    have he' : ray v = ray (out E) :=
      ray_of_mem hv (two_cuts_line hn (E.point_x 0 0 1) (E.point_y 0 0 1)
        E.forms.ab hx hy')
    exact no_two_cycle P.table.sq.base.finite hi hn (points P) (ray_edge h₁ he' rfl)
  exact mixed P (J.step hv h₁) hy' hz hw

end Additional


end
end G10
end QR3
end PU2
