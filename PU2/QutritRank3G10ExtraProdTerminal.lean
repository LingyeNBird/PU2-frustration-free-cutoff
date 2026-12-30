module

public import PU2.QutritRank3G10ExtraProdReduction

@[expose] public section


/-!
# Terminal degree bounds for P and L

Compare the rows J₀ = PU and J₁ = PX after appending Y, then X
and Z. The difference r−p forces JUX to vanish for either row.
This suffices to check all shortest block prefixes.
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

namespace Form
variable (D : Form X Y Z k l p q r s)
include D

lemma rows (hp : p ≠ 0) (hr : p ≠ r) (hh : J * H X Z p = A)
    (hy : A*Y = 0) (ha : A*X + p • (A*Z) = 0) :
    J*X*Z*X = 0 ∧ J*X*X*X = A*X ∧ J*X*X*Z = A*Z := by
  have h₁ := congrArg (fun u => u*Y) hh
  rw [hy,H,mul_add,mul_smul_comm,add_mul,smul_mul_assoc,mul_assoc _ (X*X),D.zero_y,
    mul_zero,zero_add,mul_assoc] at h₁
  have hn : J*N X Z p r = 0 := by
    rw [← neg_eq_zero,← mul_neg,← D.uy,mul_smul_comm,Graded.Cubic.cancel_scale hp h₁,smul_zero]
  have hx := congrArg (fun u => u*X) hh
  have hz := congrArg (fun u => u*Z) hh
  simp only [N,H,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,← mul_assoc,D.zero_z,
    smul_zero,add_zero] at hn hx hz
  have hu : J*X*Z*X = 0 := by
    apply Graded.Cubic.cancel_scale (sub_ne_zero.mpr hr)
    linear_combination (norm := module) hx + p • hz - hn + ha
  rw [hu,smul_zero,add_zero] at hx
  exact ⟨hu,hx,hz⟩

lemma small (hp : p ≠ 0) (hr : p ≠ r) (hh : J * H X Z p = 0) :
    Blocks X Z 2 J := by
  obtain ⟨hu,hx,hz⟩ := D.rows hp hr hh (zero_mul _) (by simp)
  apply Blocks.step D.zz
  · exact Blocks.one (hx.trans (zero_mul _)) (hz.trans (zero_mul _))
  rw [Blocks,Kill,← mul_assoc J X Z,hu]


lemma large (hp : p ≠ 0) (hr : p ≠ r) (hh : B*H X Z p = 0)
    (he : J*H X Z p = -r • (B*X)) : Blocks X Z 3 J := by
  have h₀ := D.rows hp hr hh (zero_mul _) (by simp)
  simp only [zero_mul] at h₀
  have ha : -r • (B*X) * X + p • (-r • (B*X) * Z) = 0 := by
    rw [H,mul_add,mul_smul_comm,← mul_assoc,← mul_assoc] at hh
    rw [smul_mul_assoc,smul_mul_assoc]
    linear_combination (norm := module) (-r) • hh
  obtain ⟨hu,hx,hz⟩ := D.rows hp hr he (by rw [smul_mul_assoc,D.zero_y,smul_zero]) ha
  rw [smul_mul_assoc] at hx hz
  apply Blocks.step D.zz
  · apply Blocks.step D.zz
    · apply Blocks.one
      · rw [hx,smul_mul_assoc,h₀.2.1,smul_zero]
      rw [hx,smul_mul_assoc,h₀.2.2,smul_zero]
    rw [Blocks,Kill,← mul_assoc (J*X) X Z,hz,smul_mul_assoc,h₀.1,smul_zero]
  rw [Blocks,← mul_assoc J X Z,hu]
  exact Kill.zero _ _ _

lemma block_bounds (hp : p ≠ 0) (hr : p ≠ r) :
    Blocks X Z 4 (P X Z l p q r s) ∧ Blocks X Z 3 (L X Z k l p r s) := by
  have h₀ := D.small hp hr D.lower
  have h₁ := D.large hp hr D.lower D.upper
  refine ⟨Blocks.step D.zz h₁ h₀,Blocks.step D.zz ?_ ?_⟩
  · rw [eq_neg_of_add_eq_zero_left D.block_relation,← neg_one_smul ℂ]
    exact h₀.smul _
  rw [D.terminal.1]
  exact Blocks.zero _ _ _

end Form
end Additional

end
end G10
end QR3
end PU2
