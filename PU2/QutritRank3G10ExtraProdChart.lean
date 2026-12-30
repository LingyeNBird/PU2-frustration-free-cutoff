module

public import PU2.QutritRank3G10OneSide

@[expose] public section


/-!
# An extra product beside the square

Retain the original normal form, with arbitrary nonzero coefficient
of yy. This keeps the changes of basis rational. The same equation
is used both in the word algebra and for trial representations.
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

def form (X Y Z : F) (k l p q r s : ℂ) :=
  X*X + p • (X*Z) + (k • (Y*X) + l • (Y*Y) + q • (Y*Z)) +
    (r • (Z*X) + s • (Z*Y))

structure Form (X Y Z : F) (k l p q r s : ℂ) : Prop where
  xy : X*Y = 0
  zz : Z*Z = 0
  sum : form X Y Z k l p q r s = 0

variable (P : ProdForm h z E S)
include P

lemma relation :
    S = tensorVecQ E.x E.x + P.p • tensorVecQ E.x z +
      (P.k • tensorVecQ E.y E.x + P.l • tensorVecQ E.y E.y + P.q • tensorVecQ E.y z) +
      (P.r • tensorVecQ z E.x + P.s • tensorVecQ z E.y) := by
  calc
    _ = _ := E.pair_rows S
    _ = _ := by
      change tensorVecQ E.x P.X + tensorVecQ E.y P.Y + tensorVecQ z P.Z = _
      rw [P.X_eq,P.Y_eq,P.Z_eq]
      simp only [tensor_add_right,tensor_scale_right]

lemma laws : Form (gen h E.x) (gen h E.y) (gen h z) P.k P.l P.p P.q P.r P.s := by
  refine ⟨mul_zero_of_vanish (show Factor h E.x E.y from
    ⟨P.table.sq.base,E.nx,E.ny,P.table.fst⟩).vanish,mul_zero_of_vanish P.table.sq.vanish,?_⟩
  apply coeff_ext
  intro ψ m t
  have hh := (mem_opKerQ_iff_forall_rowSpaceQ _ _).mp
    (firstPair_mem (ψ (m+2)).property t) _ P.table.snd
  conv_lhs at hh => rw [relation P]
  simp only [add_dotProduct,smul_dotProduct] at hh
  simp only [form,map_add,map_smul,coeff_pair,val₂_sum,map_zero]
  exact hh

lemma model {f : V →ₗ[ℂ] F} (H : Form (f E.x) (f E.y) (f z) P.k P.l P.p P.q P.r P.s) :
    ProductOK h f := by
  intro φ
  have h₀ := congrArg φ H.sum
  simp only [form,map_add,map_smul,map_zero] at h₀
  rw [P.table.pair]
  have he : S ⬝ᵥ factors f φ = 0 := by
    conv_lhs => rw [relation P]
    simp only [add_dotProduct,smul_dotProduct,← val₂_sum,factors_eval]
    exact h₀
  exact ⟨by rw [← val₂_sum,factors_eval,H.zz,map_zero],
    by rw [← val₂_sum,factors_eval,H.xy,map_zero],he⟩

lemma branch : Branches h E.a := by
  have he : succ h E.a = LinearMap.ker (ev P.Y) := by
    ext v
    rw [mem_succ,P.edge_a,ev_comm,LinearMap.mem_ker]
  rw [Branches,he,plane_dim P.Y_ne]

lemma incoming : Inbound h E.a E.a := root P.table.sq.base E.na (branch P)

omit P in
def turnAxes (E : Axes z) : Axes z :=
  ⟨E.a,E.b,E.d,E.y,E.x,E.ay,E.ax,E.az,E.by0,E.bx,E.bz,E.dy,E.dx,E.dz⟩

lemma turn (hp : P.p = 0) :
    ∃ (Q : ProdForm (revOp h) z (turnAxes E) (P.l⁻¹ • flipPair S)), Q.s = 0 := by
  have ht := P.table.reverse.shear 0 (inv_ne_zero P.nz)
  rw [flip_tensor,zero_smul,sub_zero] at ht
  have hu : ProdForm (revOp h) z (turnAxes E) (P.l⁻¹ • flipPair S) := by
    refine ⟨ht,?_,?_,?_⟩
    · change ev E.a (firstEval E.a (P.l⁻¹ • flipPair S)) = 1
      rw [map_smul,first_flip,map_smul,ev_swap_pair,smul_eq_mul]
      exact inv_mul_cancel₀ P.nz
    · change ev E.b (firstEval E.a (P.l⁻¹ • flipPair S)) = 0
      rw [map_smul,first_flip,map_smul,ev_swap_pair,P.xy,smul_zero]
    change ev E.d (firstEval E.d (P.l⁻¹ • flipPair S)) = 0
    rw [map_smul,first_flip,map_smul,ev_swap_pair,P.zz,smul_zero]
  refine ⟨hu,?_⟩
  change ev E.b (firstEval E.d (P.l⁻¹ • flipPair S)) = 0
  rw [map_smul,first_flip,map_smul,ev_swap_pair]
  change P.l⁻¹ • P.p = 0
  rw [hp,smul_zero]

end Additional


end
end G10
end QR3
end PU2
