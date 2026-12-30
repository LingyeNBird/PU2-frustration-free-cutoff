module

public import PU2.QutritRank3OnlySquare

@[expose] public section


/-!
# Normal form at two binary branches without extra products

Use the b-column of R and the a-row of S as the first two forms.
They are dual on b,a. Subtract multiples of zz to clear the last
diagonal entries. The resulting equations are

* R = x ⊗ α + w z ⊗ y, with α = x + u y + p z
* S = x ⊗ β + y ⊗ y + t z ⊗ y, with β = v y + q z.

The nonzero coefficients w and q and the restricted-row tests below
follow from the absence of any other product row.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z : V} {m n : ℕ}

variable {E : Axes z} {R S M : Pair}

structure BranchForm (h : TwoQuditOp 3) (z : V) (E : Axes z) (R S : Pair) : Prop where
  only : OnlySquare h z
  table : Table h z R S
  fa : firstEval E.a R = 0
  lb : lastEval E.b S = 0
  col : lastEval E.b R = E.x
  row : firstEval E.a S = E.y
  rd : ev E.d (firstEval E.d R) = 0
  sd : ev E.d (firstEval E.d S) = 0

theorem OnlySquare.normal (H : OnlySquare h z) (hs : ¬ SimpleOut h z) (hp : ¬ SimpleIn h z) :
    ∃ (E : Axes z) (R S : Pair), BranchForm h z E R S := by
  obtain ⟨P,ha,hb⟩ := H.sq.binary_branches hs hp
  obtain ⟨R,S,T,fa,lb,col,row⟩ := H.adapt P ha hb
  have ax : ev P.a (lastEval P.b R) = 0 := by rw [ev_swap_pair,fa,map_zero]
  have by0 : ev P.b (firstEval P.a S) = 0 := by rw [← ev_swap_pair,lb,map_zero]
  obtain ⟨E,eb,ea,ex,ey⟩ := Axes.of_dual H.sq.nz col by0 hb ax row ha
  refine ⟨E,_,_,H,E.table_normal T,?_,?_,?_,?_,E.norm_d _,E.norm_d _⟩
  · rw [E.norm_a,ea,fa]
  · rw [E.norm_lb,eb,lb]
  · rw [E.norm_lb,eb,ex]
  · rw [E.norm_a,ea,ey]

namespace BranchForm

def α (_D : BranchForm h z E R S) := firstEval E.b R
def β (_D : BranchForm h z E R S) := firstEval E.b S
def u (D : BranchForm h z E R S) := ev E.a D.α
def p (D : BranchForm h z E R S) := ev E.d D.α
def v (D : BranchForm h z E R S) := ev E.a D.β
def q (D : BranchForm h z E R S) := ev E.d D.β
def w (_D : BranchForm h z E R S) := ev E.a (firstEval E.d R)
def t (_D : BranchForm h z E R S) := ev E.a (firstEval E.d S)

variable (D : BranchForm h z E R S)
include D

lemma bα : ev E.b D.α = 1 := by rw [α,← ev_swap_pair,D.col,E.bx]
lemma aα : ev E.a D.α = D.u := rfl
lemma dα : ev E.d D.α = D.p := rfl
lemma bβ : ev E.b D.β = 0 := by rw [β,← ev_swap_pair,D.lb,map_zero]
lemma aβ : ev E.a D.β = D.v := rfl
lemma dβ : ev E.d D.β = D.q := rfl

lemma α_eq : D.α = E.x + D.u • E.y + D.p • z := by
  have hh := E.expand D.α
  rw [D.bα,one_smul] at hh
  exact hh

lemma β_eq : D.β = D.v • E.y + D.q • z := by
  have hh := E.expand D.β
  rw [D.bβ,zero_smul,zero_add] at hh
  exact hh

lemma d_row : firstEval E.d R = D.w • E.y := by
  have hb : ev E.b (firstEval E.d R) = 0 := by rw [← ev_swap_pair,D.col,E.dx]
  have he := E.expand (firstEval E.d R)
  rw [hb,D.rd,zero_smul,zero_smul,zero_add,add_zero] at he
  exact he

lemma d_row' : firstEval E.d S = D.t • E.y := by
  have hb : ev E.b (firstEval E.d S) = 0 := by rw [← ev_swap_pair,D.lb,map_zero]
  have he := E.expand (firstEval E.d S)
  rw [hb,D.sd,zero_smul,zero_smul,zero_add,add_zero] at he
  exact he

lemma R_eq : R = tensorVecQ E.x D.α + D.w • tensorVecQ z E.y := by
  have hh := E.pair_rows R
  rw [D.fa,D.d_row,tensor_zero_r,add_zero,tensor_scale_right] at hh
  exact hh

lemma S_eq : S = tensorVecQ E.x D.β + tensorVecQ E.y E.y + D.t • tensorVecQ z E.y := by
  have hh := E.pair_rows S
  rw [D.row,D.d_row',tensor_scale_right] at hh
  exact hh

lemma w_ne : D.w ≠ 0 := by
  intro he
  have hr := D.table.fst
  rw [D.R_eq,he,zero_smul,add_zero] at hr
  have hh := D.only.left_test E.bz (E.bx.trans_ne one_ne_zero) hr
  exact one_ne_zero (D.bα.symm.trans (by rw [hh,map_zero]))

lemma q_ne : D.q ≠ 0 := by
  intro he
  have hr := D.table.snd
  rw [D.S_eq,D.β_eq,he,zero_smul,add_zero,tensor_scale_right,
    ← tensor_scale_left,← tensor_add_left,← tensor_scale_left,← tensor_add_left] at hr
  have hh := D.only.right_test E.az (E.ay.trans_ne one_ne_zero) hr
  have ht := congrArg (ev E.a) hh
  rw [map_add,map_add,map_smul,map_smul,E.ax,E.ay,E.az,smul_zero,smul_zero,
    zero_add,add_zero,map_zero] at ht
  exact one_ne_zero ht

lemma abc : LinearIndependent ℂ ![D.α,D.β,E.y] := by
  apply triple_of_cancel
  intro r s t he
  have hr := congrArg (ev E.b) he
  rw [map_add,map_add,map_smul,map_smul,map_smul,D.bα,D.bβ,E.by0,smul_zero,
    smul_zero,add_zero,add_zero,smul_eq_mul,mul_one,map_zero] at hr
  rw [hr,zero_smul,zero_add] at he
  have hs := congrArg (ev E.d) he
  rw [map_add,map_smul,map_smul,D.dβ,E.dy,smul_zero,add_zero,map_zero,
    smul_eq_mul] at hs
  have h₁ := (mul_eq_zero.mp hs).resolve_right D.q_ne
  rw [h₁,zero_smul,zero_add] at he
  exact ⟨hr,h₁,(smul_eq_zero.mp he).resolve_right E.ny⟩


lemma rows (hm : M ∈ rowSpaceQ h) :
    ∃ i j k : ℂ, firstEval E.b M = j • D.α + k • D.β ∧
    firstEval E.a M = k • E.y ∧ firstEval E.d M = i • z + (j*D.w+k*D.t) • E.y := by
  obtain ⟨i,j,k,rfl⟩ := D.table.complete hm
  refine ⟨i,j,k,?_⟩
  simp only [map_add,map_smul,firstEval_tensor,E.bz,E.az,E.dz,D.fa,D.row,D.d_row,D.d_row',
    zero_smul,one_smul,smul_zero,zero_add,α,β,smul_smul,add_smul,add_assoc,true_and]

lemma only_z (hm : M ∈ rowSpaceQ h) (hb : firstEval E.b M = 0) :
    ∃ i : ℂ, M = i • tensorVecQ z z := by
  obtain ⟨i,j,k,he⟩ := D.table.complete hm
  have hh := hb
  rw [he,map_add,map_add,map_smul,map_smul,map_smul,firstEval_tensor,E.bz,zero_smul,
    smul_zero,zero_add] at hh
  have hi : LinearIndependent ℂ ![D.α,D.β] := (Frame.mk _ _ _ D.abc).ab
  obtain ⟨hj,hk⟩ := LinearIndependent.pair_iff.mp hi j k hh
  rw [hj,hk,zero_smul,zero_smul,add_zero,add_zero] at he
  exact ⟨i,he⟩

lemma two_rows_zero {m n : V} (hr : tensorVecQ E.y m + tensorVecQ z n ∈ rowSpaceQ h) :
    m = 0 := by
  obtain ⟨i,he⟩ := D.only_z hr (by
    rw [map_add,firstEval_tensor,firstEval_tensor,E.by0,E.bz,zero_smul,zero_smul,zero_add])
  have hh := congrArg (firstEval E.a) he
  rwa [map_add,map_smul,firstEval_tensor,firstEval_tensor,firstEval_tensor,E.ay,E.az,
    one_smul,zero_smul,add_zero,zero_smul,smul_zero] at hh

lemma no_loop_coeff : D.u*D.v ≠ 1 := by
  intro he
  let f := E.point (-D.u) 1 0
  have hn : f ≠ 0 := E.point_ne (Or.inr (Or.inl one_ne_zero))
  apply no_loop D.only.sq.base.finite hn
  rw [D.table.edge]
  have hx : ev f D.α = 0 := by
    unfold f
    rw [E.point_eval,D.bα,D.aα]
    ring
  have hy : ev f D.β = D.v := by
    unfold f
    rw [E.point_eval,D.bβ,D.aβ]
    ring
  have hr : firstEval f R = (-D.u) • D.α := by
    unfold f
    rw [E.point_first,D.fa,smul_zero,zero_smul,add_zero,add_zero]
    rfl
  have hs : firstEval f S = (-D.u) • D.β + E.y := by
    unfold f
    rw [E.point_first,D.row,one_smul,zero_smul,add_zero]
    rfl
  rw [hr,hs,map_smul,hx,smul_zero,map_add,map_smul,hy,smul_eq_mul,neg_mul,he]
  unfold f
  rw [E.point_z,ev_comm _ E.y,E.point_y,zero_mul,neg_add_cancel]
  exact ⟨rfl,rfl,rfl⟩

lemma p_nonzero (hu : D.u = 0) : D.p ≠ 0 := by
  intro hp
  obtain ⟨v,hv,hx,hy⟩ := common_zero E.x D.β
  have hα : D.α = E.x := by rw [D.α_eq,hu,hp,zero_smul,zero_smul,add_zero,add_zero]
  apply no_two_cycle D.only.sq.base.finite E.nb hv
  · rw [D.table.edge,E.zb,zero_mul]
    exact ⟨rfl,(ev_comm _ _).trans (show ev D.α v = 0 by rw [hα,hx]),(ev_comm _ _).trans hy⟩
  · rw [D.table.edge',E.zb,mul_zero,D.col,D.lb,map_zero,ev_comm v,hx]
    exact ⟨rfl,rfl,rfl⟩

lemma t_nonzero (hv : D.v = 0) : D.t ≠ 0 := by
  intro ht
  obtain ⟨u,hu,hy,hq⟩ := common_zero E.y (lastEval E.a R)
  have he : lastEval E.a S = E.y := by
    rw [D.S_eq,map_add,map_add,map_smul,lastEval_tensor,lastEval_tensor,lastEval_tensor,
      D.aβ,hv,E.ay,ht,zero_smul,one_smul,zero_smul,zero_add,add_zero]
  apply no_two_cycle D.only.sq.base.finite E.na hu
  · rw [D.table.edge,E.za,zero_mul,D.fa,D.row,map_zero,ev_comm u,hy]
    exact ⟨rfl,rfl,rfl⟩
  · rw [D.table.edge',E.za,mul_zero,he,ev_comm u,ev_comm u,hq,hy]
    exact ⟨rfl,rfl,rfl⟩

end BranchForm
end
end QR3
end PU2
