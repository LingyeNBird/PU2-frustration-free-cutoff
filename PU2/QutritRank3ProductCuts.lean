module

public import PU2.QutritRank3ProductCycles

@[expose] public section


/-!
# Cubic cuts for the extra-product form

Test the forms y and Y. If either cut misses a vector, take the
quadratic lifts at A b - B a and A d - C a, where A,B,C are its
values at a,b,d. The b,d rows of the first lift and the b,a rows of
the second one suffice. The permitted comparisons force the second
multiplier to vanish, which contradicts the lift at a.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}
open Head

namespace ProdForm

variable {S : Pair} {E : Axes z} (P : ProdForm h z E S)
variable {A B C : ℂ}

def liftAt (_P : ProdForm h z E S) (u v w : V) (i j k : ℂ) :=
  Head.residual z (tensorVecQ E.x E.y) S u v w (E.point i j k)

include P

lemma lift_b (u v w : V) (i j k : ℂ) :
    firstEval E.b (P.liftAt u v w i j k) = (i+j*P.k+k*P.r) • v := by
  rw [liftAt,Head.residual,firstEval_tensor,ev_comm _ E.x,E.point_x,P.first,E.point_z,
    map_add,map_add,map_smul,firstEval_tensor,firstEval_tensor,firstEval_tensor,E.bz,
    map_smul,E.by0,smul_zero,zero_smul,zero_smul,smul_zero,zero_add,add_zero,
    map_add,map_add,map_smul,map_smul,map_smul,P.Xb,P.Yb,P.Zb,smul_eq_mul,
    smul_eq_mul,smul_eq_mul,mul_one]

lemma lift_a (u v w : V) (i j k : ℂ) :
    firstEval E.a (P.liftAt u v w i j k) = i • u + (j*P.l+k*P.s) • v := by
  rw [liftAt,Head.residual,firstEval_tensor,ev_comm _ E.x,E.point_x,P.first,E.point_z,
    map_add,map_add,map_smul,firstEval_tensor,firstEval_tensor,firstEval_tensor,E.az,
    map_smul,E.ay,smul_eq_mul,mul_one,zero_smul,smul_zero,add_zero,
    map_add,map_add,map_smul,map_smul,map_smul,P.Xa,P.Ya,P.Za,smul_zero,zero_add,
    smul_eq_mul,smul_eq_mul]

lemma lift_d (u v w : V) (i j k : ℂ) :
    firstEval E.d (P.liftAt u v w i j k) = (i*P.p+j*P.q) • v + k • w := by
  rw [liftAt,Head.residual,firstEval_tensor,ev_comm _ E.x,E.point_x,P.first,E.point_z,
    map_add,map_add,map_smul,firstEval_tensor,firstEval_tensor,firstEval_tensor,E.dz,
    map_smul,E.dy,smul_zero,zero_smul,one_smul,zero_add,
    map_add,map_add,map_smul,map_smul,map_smul,P.Xd,P.Yd,P.Zd,smul_zero,add_zero,
    smul_eq_mul,smul_eq_mul]

lemma lift_one (h₁ : P.liftAt u v w A (-B) 0 ∈ rowSpaceQ h) :
    ∃ c f m : ℂ, (A-B*P.k) • v = c • E.y + f • P.X ∧
      (A*P.p-B*P.q) • v = m • z + f • P.Z := by
  obtain ⟨m,c,f,hb,_,hd⟩ := P.rows _ h₁
  rw [P.lift_b,neg_mul,zero_mul,add_zero,← sub_eq_add_neg] at hb
  rw [P.lift_d,neg_mul,zero_smul,add_zero,← sub_eq_add_neg] at hd
  exact ⟨c,f,m,hb,hd⟩

lemma lift_two (h₂ : P.liftAt u v w 0 (-C) A ∈ rowSpaceQ h) :
    ∃ c g : ℂ, (A*P.r-C*P.k) • v = c • E.y + g • P.X ∧
      (A*P.s-C*P.l) • v = g • P.Y := by
  obtain ⟨_,c,g,hb,ha,_⟩ := P.rows _ h₂
  rw [P.lift_b,neg_mul,zero_add,add_comm (-(C*P.k)),← sub_eq_add_neg] at hb
  rw [P.lift_a,neg_mul,zero_smul,zero_add,add_comm (-(C*P.l)),← sub_eq_add_neg] at ha
  exact ⟨c,g,hb,ha⟩

lemma nonsingular {f g c d m : ℂ} (ht : P.Test A B C) (hg : g ≠ 0)
    (h₁ : (A-B*P.k) • v = c • E.y + f • P.X)
    (h₂ : (A*P.p-B*P.q) • v = m • z + f • P.Z)
    (h₃ : (A*P.r-C*P.k) • v = d • E.y + g • P.X)
    (h₄ : (A*P.s-C*P.l) • v = g • P.Y) : False := by
  have e₁ := congrArg (ev E.b) h₁
  have e₂ := congrArg (ev E.b) h₂
  have e₃ := congrArg (ev E.b) h₃
  have e₄ := congrArg (ev E.d) h₃
  have e₅ := congrArg (ev E.b) h₄
  have e₆ := congrArg (ev E.d) h₄
  simp only [map_smul,map_add,smul_eq_mul,E.by0,E.dy,E.bz,P.Xb,P.Zb,P.Yb,P.Xd,P.Yd,
    mul_zero,mul_one,zero_add] at e₁ e₂ e₃ e₄ e₅ e₆
  exact P.scalar_exclusion ht hg e₁ e₂ e₃ e₄ e₅ e₆

lemma lift_zero (ht : P.Test A B C)
    (h₁ : P.liftAt u v w A (-B) 0 ∈ rowSpaceQ h)
    (h₂ : P.liftAt u v w 0 (-C) A ∈ rowSpaceQ h) : v = 0 := by
  obtain ⟨c,f,m,e₁,e₂⟩ := P.lift_one h₁
  obtain ⟨d,g,e₃,e₄⟩ := P.lift_two h₂
  by_cases hg : g = 0
  · rw [hg,zero_smul] at e₄
    rcases smul_eq_zero.mp e₄ with he | he
    · obtain ⟨rfl,rfl,rfl,hs⟩ := P.test_zero ht he
      rw [zero_mul,sub_zero,one_smul] at e₁
      rw [one_mul,zero_mul,sub_zero] at e₂
      exact P.singular_exclusion hs e₁ e₂
    · exact he
  exact (P.nonsingular ht hg e₁ e₂ e₃ e₄).elim

theorem surjective {L : V} (ht : P.Test (ev E.a L) (ev E.b L) (ev E.d L)) :
    CutOnto h L := by
  by_contra hn
  obtain ⟨u,v,w,hv⟩ := P.table.lift hn
  have he : v = 0 := by
    apply P.lift_zero (u := u) (w := w) ht
    · apply (hv _).mpr
      rw [ev_comm,E.point_eval]
      ring
    · apply (hv _).mpr
      rw [ev_comm,E.point_eval]
      ring
  apply P.test_nz ht
  rw [ev_comm]
  apply (hv _).mp
  rw [Head.residual,he,tensor_zero_r,firstEval_tensor,E.ax,zero_smul,tensor_zero_l,
    E.za,zero_smul,add_zero,add_zero]
  exact Submodule.zero_mem _

lemma cut_y : CutOnto h E.y :=
  P.surjective (Or.inl ⟨E.ay,E.by0,E.dy⟩)

lemma cut_Y : CutOnto h P.Y := P.surjective (Or.inr ⟨P.Ya,P.Yb,P.Yd⟩)

theorem full : Full h z (tensorVecQ E.x E.y) S := by
  apply P.table.full_triangle E.za E.zb _ P.cut_Y
  · rw [firstEval_tensor,E.bx,one_smul]
    exact P.cut_y
  · rw [firstEval_tensor,E.ax,zero_smul]

theorem estimate : SquareBounds h := P.table.estimate P.full

end ProdForm

theorem Square.extra_bounds (A : Square h z) (hx : Extra h z) : SquareBounds h := by
  obtain ⟨_,_,P⟩ := A.extra_normal hx
  exact P.estimate

end
end QR3
end PU2
