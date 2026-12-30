module

public import PU2.QutritRank3G9ProductFrame

@[expose] public section


/-!
# The last row determined by the four predecessors

Use z = w + c x + d y for the equation at a. The edges q to p and
r to q determine two of the three binary coefficients of the last row.
The edge s to r makes the remaining parameter nonzero. Comparing the
two reductions of y w z and appending z gives a binary quartic.
-/
namespace PU2.QR3.G9
open QBranch QBoundary QFront QWord EdgeRank QSkew
open scoped BigOperators Matrix Pointwise
noncomputable section

variable {h : TwoQuditOp 3} {a b u v w x y z t : V} {m n : ℕ}

variable {E : Type} [Ring E] [Algebra ℂ E]

structure ProductRule (X Y W Z : E) (c d e : ℂ) : Prop where
  xy : X * Y = 0
  yw : Y * W = X ^ 2
  last : Z = W + c • X + d • Y
  wz : W * Z = X * W + (e-1) • X ^ 2 + e • (Y ^ 2 - Y * X)
  off : c + d ≠ 0
  nz : e ≠ 0

namespace Aligned
variable {C : Chain h a t 4} (A : Aligned C x y w)

include A in
lemma ws : ev w C.s ≠ 0 := by
  intro he
  have hi := li_of_not_smul A.duo.nx (y := w) (by
    intro c hc
    apply A.wa
    rw [← hc,ev_comm,map_smul,ev_comm,A.duo.first,smul_zero])
  exact C.apart (by decide : 3 < 4) (by decide : 2 < 4) (by decide)
    (ray_of_mem (C.nz _) (two_cuts_line (C.nz _) A.xr A.wr hi A.xs he))

include A in
lemma last_row (hz : ev z a = ev w a)
    (hm : symb h w * symb h z - symb h x * symb h w ∈ S h a 2) :
    ∃ e : ℂ, e ≠ 0 ∧ symb h w * symb h z =
      symb h x * symb h w + (e-1) • symb h x ^ 2 +
        e • (symb h y ^ 2 - symb h y * symb h x) := by
  obtain ⟨v,hv,b,hb⟩ := rank_one_square A.duo A.factor hm
  obtain ⟨g,e,rfl⟩ := A.duo.expand hv
  have test (p q : V) (he : tensorVecQ p q ∈ opKerQ h) :
      ev w p * ev z q - ev x p * ev w q =
        ev y p * (g * ev x q + e * ev y q) + b * (ev x p * ev x q) := by
    obtain ⟨φ,hφ⟩ := pair_test he
    have ht := congrArg φ hb
    rw [map_sub,map_add,map_smul,pow_two,hφ,hφ,hφ,hφ,val₂_tensor,val₂_tensor,
      val₂_tensor,val₂_tensor,ev_comm (g • x + e • y),map_add,map_smul,map_smul,
      ev_comm q x,ev_comm q y,smul_eq_mul,smul_eq_mul,smul_eq_mul] at ht
    exact ht
  have hr : ev z C.r ≠ 0 := by
    have hl : succ h a ≤ LinearMap.ker (ev z) := by
      intro v hv
      have he := test a v hv
      rw [A.duo.first,A.duo.second,zero_mul,sub_zero,zero_mul,zero_mul,mul_zero,zero_add] at he
      exact LinearMap.mem_ker.mpr ((mul_eq_zero.mp he).resolve_left A.wa)
    have hn : z ≠ 0 := fun h => A.wa (by rw [← hz,h,ev_comm,map_zero])
    have hs := Submodule.eq_of_le_of_finrank_eq hl (C.fan.rank.trans (plane_dim hn).symm)
    intro he
    exact C.fan.no_back C.path C.start 3 (by
      rw [← mem_succ,hs,LinearMap.mem_ker]
      exact he)
  have en : e ≠ 0 := by
    intro he
    have ht := test C.s C.r C.sr
    rw [A.xs,A.xr,he] at ht
    exact mul_ne_zero A.ws hr (by simpa using ht)
  have ge : g = -e := by
    have ht := test C.r C.q C.rq
    rw [A.wr,A.xr,A.yq] at ht
    apply eq_neg_of_add_eq_zero_left
    apply (mul_eq_zero.mp (show (g+e) * ev x C.q = 0 from ?_)).resolve_right A.xq
    apply (mul_eq_zero.mp (show ev y C.r * ((g+e) * ev x C.q) = 0 from ?_)).resolve_left A.yr
    linear_combination -ht
  have be : b = e-1 := by
    have ht := test C.q C.p C.qp
    rw [A.wq,A.wp,A.yq,A.yp,ge] at ht
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (b-(e-1)) * (ev x C.q * ev x C.p) = 0 from ?_)).resolve_right
      (mul_ne_zero A.xq A.xp)
    linear_combination -ht
  refine ⟨e,en,?_⟩
  rw [sub_eq_iff_eq_add] at hb
  rw [hb,ge,be,map_add,map_smul,map_smul,mul_add,mul_smul_comm,mul_smul_comm,
    pow_two (symb h y)]
  module

include A in
theorem presentation :
    ∃ z c d e, ProductRule (symb h x) (symb h y) (symb h w) (symb h z) c d e := by
  obtain ⟨z,hq,hz,he⟩ := A.third
  obtain ⟨c,d,hs,hn⟩ := A.last_terms hz hq
  obtain ⟨e,hne,hr⟩ := A.last_row hz he
  exact ⟨z,c,d,e,product_word A.factor,A.rule,by rw [hs,map_add,map_add,map_smul,map_smul],hr,hn,hne⟩

end Aligned

namespace ProductRule
variable {X Y W Z : E} {c d e : ℂ} (R : ProductRule X Y W Z c d e)
include R

lemma cube : X ^ 3 = 0 := by
  rw [pow_succ' X 2,← R.yw,← mul_assoc,R.xy,zero_mul]

lemma xz : X * Z = X * W + c • X ^ 2 := by
  rw [R.last,mul_add,mul_add,mul_smul_comm,mul_smul_comm,R.xy,smul_zero,add_zero,pow_two]

lemma xxz : X ^ 2 * Z = X ^ 2 * W := by
  rw [pow_two,mul_assoc,R.xz,mul_add,mul_smul_comm,← pow_succ',R.cube,smul_zero,add_zero,mul_assoc]

lemma yz : Y * Z = X ^ 2 + c • (Y*X) + d • Y ^ 2 := by
  rw [R.last,mul_add,mul_add,mul_smul_comm,mul_smul_comm,R.yw,pow_two Y]

lemma xwz : X * W * Z = X ^ 2 * W := by
  rw [mul_assoc,R.wz,mul_add,mul_add,mul_smul_comm,mul_smul_comm,← pow_succ',R.cube,
    smul_zero,add_zero,mul_sub,pow_two Y,← mul_assoc X Y,← mul_assoc X Y,R.xy,zero_mul,
    zero_mul,sub_zero,smul_zero,add_zero,pow_two,mul_assoc]

lemma xxwz : X ^ 2 * W * Z = 0 := by
  rw [pow_two, mul_assoc X X, mul_assoc X (X*W),R.xwz,← mul_assoc,← pow_succ',R.cube,zero_mul]

lemma overlap :
    X ^ 2 * W = Y * X * W + (e-1) • (Y * X ^ 2) + e • (Y ^ 3 - Y ^ 2 * X) := by
  calc
    _ = Y * (W*Z) := by rw [← mul_assoc,R.yw,R.xxz]
    _ = _ := by
      rw [R.wz,mul_add,mul_add,mul_smul_comm,mul_smul_comm,mul_sub,pow_succ' Y 2,
        pow_two Y,mul_assoc Y X,mul_assoc Y Y]

lemma overlap_next :
    Y * X ^ 2 * W = Y ^ 2 * X * W + (e-1) • (Y ^ 2 * X ^ 2) +
      e • (Y ^ 4 - Y ^ 3 * X) := by
  rw [mul_assoc Y (X ^ 2),R.overlap,pow_succ' Y 3,pow_succ' Y 2,pow_two Y]
  simp only [mul_add,mul_sub,mul_smul_comm,mul_assoc]

theorem quartic :
    (e-c) • (Y ^ 2 * X ^ 2 - Y ^ 3 * X) + (e+d) • Y ^ 4 = 0 := by
  have h₁ : Y*X*W*Z = Y * X ^ 2 * W := by
    rw [mul_assoc Y X W,mul_assoc Y (X*W) Z,R.xwz,← mul_assoc]
  have h₂ : Y * X ^ 2 * Z = Y * X ^ 2 * W := by
    rw [mul_assoc,R.xxz,mul_assoc]
  have h₃ : Y ^ 3 * Z = Y ^ 2 * X ^ 2 + c • (Y ^ 3 * X) + d • Y ^ 4 := by
    rw [pow_succ Y 2,mul_assoc (Y ^ 2) Y Z,R.yz,show Y ^ 4 = Y ^ 2 * Y ^ 2 from pow_add Y 2 2]
    simp only [mul_add,mul_smul_comm,mul_assoc]
  have h₄ : Y ^ 2 * X * Z = Y ^ 2 * X * W + c • (Y ^ 2 * X ^ 2) := by
    rw [mul_assoc,R.xz,mul_add,mul_smul_comm,mul_assoc]
  have hh := congrArg (· * Z) R.overlap
  rw [R.xxwz,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,sub_mul,
    h₁,h₂,h₃,h₄,R.overlap_next] at hh
  apply (smul_eq_zero.mp (show e • ((e-c) • (Y ^ 2 * X ^ 2 - Y ^ 3 * X) +
    (e+d) • Y ^ 4) = 0 from ?_)).resolve_left R.nz
  rw [hh]
  module

end ProductRule

end
end PU2.QR3.G9
