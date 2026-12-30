module

public import PU2.QutritRank3BranchForm

@[expose] public section


/-!
# Both binary branches with only the square product

For either cutting form the quadratic lifts have just three rows
to compare. The y test eliminates the second multiplier using the
exceptional case v=0. For the α test we first eliminate the b-row.
When the coefficient u is nonzero this leaves a product with a
nonzero binary component, excluded by the binary loop test. When
u is zero, independence of α,β,y finishes the comparison.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}
open Head

lemma proportional {r s : ℂ} (hr : r ≠ 0) (he : r • x + s • y = 0) :
    ∃ k : ℂ, x = k • y := by
  refine ⟨r⁻¹ * (-s),?_⟩
  rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_left he,inv_smul_smul₀ hr]

namespace BranchForm
variable {E : Axes z} {R S : Pair} (D : BranchForm h z E R S)
variable {f g m : V}

def Q (D : BranchForm h z E R S) (f g : V) := tensorVecQ D.α f + tensorVecQ D.β g

def Z (D : BranchForm h z E R S) (f g m : V) :=
  tensorVecQ E.y (D.w • f + D.t • g) + tensorVecQ z m

include D

lemma lift_b (f g m : V) : Head.residual z R S f g m E.b = D.Q f g := by
  rw [Head.residual,E.zb,zero_smul,add_zero]
  rfl

lemma lift_a (f g m : V) : Head.residual z R S f g m E.a = tensorVecQ E.y g := by
  rw [Head.residual,E.za,zero_smul,add_zero,D.fa,tensor_zero_l,zero_add,D.row]

lemma lift_d (f g m : V) : Head.residual z R S f g m E.d = D.Z f g m := by
  rw [Head.residual,E.zd,one_smul,D.d_row,D.d_row',tensor_scale_left,tensor_scale_left,
    Z,tensor_add_right,tensor_scale_right,tensor_scale_right]

omit D in
lemma lift_sub (f g m x y : V) (r : ℂ) :
    Head.residual z R S f g m (x-r • y) =
      Head.residual z R S f g m x - r • Head.residual z R S f g m y := by
  simp only [Head.residual,first_eval_sub,first_eval_smul,map_sub,map_smul,
    tensor_sub_left,tensor_scale_left]
  module

lemma Q_prop {k : ℂ} (he : f = k • g) : D.Q f g = tensorVecQ (k • D.α + D.β) g := by
  rw [Q,he,tensor_scale_right,← tensor_scale_left,← tensor_add_left]

lemma y_force (hb : D.Q f g ∈ rowSpaceQ h) (hd : D.Z f g m ∈ rowSpaceQ h) : g = 0 := by
  have hh := D.two_rows_zero hd
  obtain ⟨k,hk⟩ := proportional D.w_ne hh
  rw [D.Q_prop hk] at hb
  by_contra hg
  have e₁ : k = 0 := by
    by_contra hn
    apply hg
    apply D.only.left_test E.bz _ hb
    rwa [map_add,map_smul,D.bα,D.bβ,smul_eq_mul,mul_one,add_zero]
  rw [e₁,zero_smul,zero_add] at hb
  have e₂ : D.v = 0 := by
    by_contra hn
    exact hg (D.only.left_test E.az hn hb)
  rw [hk,e₁,zero_smul,smul_zero,zero_add] at hh
  exact hg ((smul_eq_zero.mp hh).resolve_left (D.t_nonzero e₂))

theorem cut_y : CutOnto h E.y := by
  apply D.table.cut_of_two_rows (E.ya.trans_ne one_ne_zero) E.yb E.yd
  intro f g m hb hd
  rw [D.lift_b] at hb
  rw [D.lift_d] at hd
  rw [D.lift_a,D.y_force hb hd,tensor_zero_r]
  exact Submodule.zero_mem _


lemma alpha_cancel
    (h₁ : tensorVecQ E.y g - D.u • D.Q f g ∈ rowSpaceQ h)
    (h₂ : D.Z f g m - D.p • D.Q f g ∈ rowSpaceQ h) :
    (D.u*D.w) • f + (D.u*D.t-D.p) • g = 0 := by
  have hh := (rowSpaceQ h).sub_mem ((rowSpaceQ h).smul_mem D.u h₂)
    ((rowSpaceQ h).smul_mem D.p h₁)
  apply D.two_rows_zero (n := D.u • m)
  have he :
      tensorVecQ E.y ((D.u*D.w) • f + (D.u*D.t-D.p) • g) + tensorVecQ z (D.u • m) =
      D.u • (D.Z f g m - D.p • D.Q f g) - D.p • (tensorVecQ E.y g - D.u • D.Q f g) := by
    simp only [Z,tensor_add_right,tensor_scale_right]
    module
  exact he.symm ▸ hh

lemma alpha_nonzero (hu : D.u ≠ 0)
    (h₁ : tensorVecQ E.y g - D.u • D.Q f g ∈ rowSpaceQ h)
    (h₂ : D.Z f g m - D.p • D.Q f g ∈ rowSpaceQ h) : D.Q f g = 0 := by
  obtain ⟨k,hk⟩ := proportional (mul_ne_zero hu D.w_ne) (D.alpha_cancel h₁ h₂)
  have he := D.Q_prop hk
  rw [he,← tensor_scale_left,← tensor_sub_left] at h₁
  suffices hg : g = 0 by rw [he,hg,tensor_zero_r]
  by_contra hg
  have h₀ : k = 0 := by
    by_contra hn
    apply hg
    apply D.only.left_test E.bz _ h₁
    rw [map_sub,map_smul,map_add,map_smul,E.by0,D.bα,D.bβ,add_zero,
      smul_eq_mul,smul_eq_mul,mul_one,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero hu hn)
  rw [h₀,zero_smul,zero_add] at h₁
  apply hg
  apply D.only.left_test E.az _ h₁
  rw [map_sub,map_smul,E.ay,D.aβ,smul_eq_mul]
  exact sub_ne_zero.mpr (Ne.symm D.no_loop_coeff)

lemma alpha_zero (hu : D.u = 0)
    (h₁ : tensorVecQ E.y g - D.u • D.Q f g ∈ rowSpaceQ h)
    (h₂ : D.Z f g m - D.p • D.Q f g ∈ rowSpaceQ h) : D.Q f g = 0 := by
  rw [hu,zero_smul,sub_zero] at h₁
  have hg := D.only.left_test E.az (E.ay.trans_ne one_ne_zero) h₁
  rw [hg,Q,tensor_zero_r,add_zero] at h₂ ⊢
  rw [Z,smul_zero,add_zero] at h₂
  obtain ⟨_,j,k,hb,ha,_⟩ := D.rows h₂
  rw [map_sub,map_add,map_smul,firstEval_tensor,firstEval_tensor,firstEval_tensor,
    E.by0,E.bz,D.bα,zero_smul,zero_smul,one_smul,zero_add,zero_sub] at hb
  rw [map_sub,map_add,map_smul,firstEval_tensor,firstEval_tensor,firstEval_tensor,
    E.ay,E.az,D.aα,hu,one_smul,zero_smul,zero_smul,add_zero,smul_zero,sub_zero] at ha
  have hh : (D.w*j) • D.α + (D.w*k) • D.β + (D.p*k) • E.y = 0 := by
    rw [mul_smul,mul_smul,mul_smul,← smul_add,← hb,← ha]
    module
  have hk := (mul_eq_zero.mp (triple_cancel D.abc hh).2.2).resolve_left (D.p_nonzero hu)
  rw [hk,zero_smul] at ha
  rw [(smul_eq_zero.mp ha).resolve_left D.w_ne,tensor_zero_r]

theorem cut_alpha : CutOnto h D.α := by
  have hu : ev D.α (E.a - D.u • E.b) = 0 := by
    rw [map_sub,map_smul,ev_comm D.α E.a,ev_comm D.α E.b,D.bα,D.aα,smul_eq_mul,mul_one,sub_self]
  have hp : ev D.α (E.d - D.p • E.b) = 0 := by
    rw [map_sub,map_smul,ev_comm D.α E.d,ev_comm D.α E.b,D.bα,D.dα,smul_eq_mul,mul_one,sub_self]
  apply D.table.cut_of_two_rows (((ev_comm _ _).trans D.bα).trans_ne one_ne_zero) hu hp
  intro f g m ha hd
  rw [lift_sub,D.lift_a,D.lift_b] at ha
  rw [lift_sub,D.lift_d,D.lift_b] at hd
  rw [D.lift_b]
  by_cases h₀ : D.u = 0
  · rw [D.alpha_zero h₀ ha hd]
    exact Submodule.zero_mem _
  · rw [D.alpha_nonzero h₀ ha hd]
    exact Submodule.zero_mem _

theorem full : Full h z R S :=
  D.table.full_triangle E.za E.zb D.fa (by rw [D.row]; exact D.cut_y) D.cut_alpha

theorem estimate : SquareBounds h := D.table.estimate D.full

end BranchForm

theorem OnlySquare.bounds (H : OnlySquare h z) : SquareBounds h := by
  by_cases ho : SimpleOut h z
  · exact (H.sq.simple_out ho).2
  by_cases hi : SimpleIn h z
  · exact H.sq.simple_in hi
  obtain ⟨_,_,_,D⟩ := H.normal ho hi
  exact D.estimate

end
end QR3
end PU2
