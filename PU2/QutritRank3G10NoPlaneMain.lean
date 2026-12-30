module

public import PU2.QutritRank3G10NoPlaneOneLossCrossed
public import PU2.QutritRank3G10NoPlaneOneLossCoefficients
public import PU2.QutritRank3G10NoPlaneDoubleLoss

@[expose] public section


/-!
# Theorem D for the rank-three square case

Suppose there are no predecessor or successor planes. We show that
one of the two oriented generic boundary spaces in degree five has
dimension at most two.

* The binary divisor is either a double point or two distinct points.
  The double case uses the value and the variation at the same point.
* For a split divisor, simultaneous failure in both orientations first
  rules out a common root, then forces exactly one loss. Reversal and
  the chord equation leave only the fixed alignment.
* Two evaluations of the fixed-target identity force the two fixed
  points to coincide and the linear part to have a unit eigenvalue.
  A second point of the hyperbola then gives a forbidden product cycle.

The final theorem obtains the square from the two dimension equalities
and failure of survival at all lengths. No additional assumption on the
operator is used.
-/

namespace PU2.QR3.G10NoPlane

open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z : V}

namespace Chart
variable (S : Chart)

/-- At a coincident fixed point the other intersection is described
by u = l(1-c). Both equations follow from the second coefficient. -/
lemma fixed_parameter (he : S.l^2*(1-S.c) = 1) :
    ∃ u : ℂ, S.l*u = 1 ∧ u^2 = 1-S.c := by
  refine ⟨S.l*(1-S.c),?_,?_⟩
  · linear_combination he
  · linear_combination (1-S.c)*he

/-- Factor the conic constant without extracting a square root. -/
lemma second_point {u : ℂ} (hu : u^2 = 1-S.c) (hk : S.k = -S.c) :
    1-u ≠ 0 ∧ S.P (1-u) = (1-u,-(1+u)) := by
  have hc : (1-u)*(1+u) = S.c := by
    linear_combination -hu
  have hn : 1-u ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hc
    exact S.hc hc.symm
  refine ⟨hn,?_⟩
  apply Prod.ext
  · rfl
  · change S.k/(1-u) = -(1+u)
    rw [div_eq_iff hn,hk]
    linear_combination hc

/-- The affine map fixes this second point. -/
lemma second_fixed (hp : S.T S.P₁ = S.P₁) (hd : S.d = 1) (hk : S.k = -S.c)
    {u : ℂ} (hl : S.l*u = 1) (hu : u^2 = 1-S.c) :
    S.T (S.P (1-u)) = S.P (1-u) := by
  obtain ⟨hx,hy⟩ := S.shift_fixed hp
  have he : S.l*(1-S.c) = u := by
    rw [← hu]
    linear_combination u*hl
  rw [(S.second_point hu hk).2,T,hx,hy,hd,hk]
  apply Prod.ext
  · dsimp only
    linear_combination -he
  · dsimp only
    linear_combination -he + (S.c-1)*hl

/-- The slope needed by the successor formula is also the first
coordinate of the fixed point. -/
lemma compatible_point (hp : S.T S.P₁ = S.P₁) (hd : S.d = 1) (hk : S.k = -S.c)
    (he : S.l^2*(1-S.c) = 1) :
    ∃ s : ℂ, s ≠ 0 ∧ S.T (S.P s) = S.P s ∧ -S.c+S.d*s = s*(s-1) := by
  obtain ⟨u,hl,hu⟩ := S.fixed_parameter he
  refine ⟨1-u,(S.second_point hu hk).1,S.second_fixed hp hd hk hl hu,?_⟩
  rw [hd]
  linear_combination -hu

end Chart

namespace Split
variable {A : Split h z}

namespace Standard
variable (S : A.Standard)

/-- A fixed point with compatible slope in chart coordinates would
be a two-cycle between a binary point and an affine point. -/
lemma incompatible {s : ℂ} (hs : s ≠ 0)
    (ht : S.chart.T (S.chart.P s) = S.chart.P s)
    (hw : -S.chart.c+S.chart.d*s = s*(s-1)) : False := by
  apply A.no_fixed s hs
  · have hr : A.rescale (s,1/s) = S.chart.P s := by
      apply Prod.ext
      · rfl
      · change S.chart.k*(1/s) = S.chart.k/s
        ring
    rw [S.move_iff,hr]
    exact ht
  · obtain ⟨ha,hb,hc,hd,hB,hD,_⟩ := S.fields
    have hk := S.chart.hk
    rw [ha,hb,hc,hd,hB,hD]
    field_simp
    linear_combination S.chart.l*hw

include S in
/-- A fixed input and a fixed output necessarily coincide. The
second coefficient then forces the compatible point above. -/
lemma no_fixed_alignment (H : Hard h) (hg : A.good₁) (h₂ : ¬ A.good₂)
    (hp : A.move A.P₁ = A.P₁) (hq : A.move A.Q₂ = A.Q₂) : False := by
  have he := S.first_obstruction H hg h₂ hp hq
  have ht := S.mp₁₁.mp hp
  have hd := S.chart.forced_collision ht (S.mq₂₂.mp hq) he
  have hk := S.chart.forced_constant hd he
  have hv := S.second_obstruction H hg h₂ hp hq hd hk
  obtain ⟨s,hs,hf,hw⟩ := S.chart.compatible_point ht hd hk hv
  exact S.incompatible hs hf hw

end Standard

/-- This covers both common and disjoint roots. The proof of
`reduce_fixed` uses the common-root argument before normalizing. -/
theorem boundary (A : Split h z) :
    dim h 5 ≤ 2 ∨ dim (revOp h) 5 ≤ 2 := by
  by_contra hn
  have H : Hard h := ⟨(not_or.mp hn).1,(not_or.mp hn).2⟩
  obtain ⟨B,S,hg,h₂,hp,hq⟩ := A.reduce_fixed H
  exact S.no_fixed_alignment H hg h₂ hp hq

end Split

/-- Theorem D. The secant bound in at least one orientation of a
square without a predecessor plane or a successor plane. -/
theorem theorem_D
    {h : TwoQuditOp 3} {z : V} (A : QR3.Square h z)
    (hp : QBranch.NoPred h) (hs : QBranch.NoSucc h) :
    QBoundary.dim h 5 ≤ 2 ∨ QBoundary.dim (revOp h) 5 ≤ 2 := by
  rcases binary_cases A with r | d
  · obtain ⟨R⟩ := r
    obtain ⟨B⟩ := R.split hp hs
    exact B.boundary
  · obtain ⟨D⟩ := d
    exact double_case D hp hs

end
end PU2.QR3.G10NoPlane

namespace PU2

/-- The rank-three, cubic-dimension-ten instance of Theorem D,
with the unique square supplied by the finite case. -/
theorem qutrit_rank_three_g3_ten_no_plane_secant_bound
    (h : TwoQuditOp 3) (hk : Module.finrank ℂ (opKerQ h) = 6)
    (hg : Module.finrank ℂ (GroundSpace1DOpenQ h 3) = 10)
    (hp : QBranch.NoPred h) (hs : QBranch.NoSucc h)
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    QBoundary.dim h 5 ≤ 2 ∨ QBoundary.dim (revOp h) 5 ≤ 2 := by
  obtain ⟨z,A⟩ := (QR3.FinCase.mk hk hn).ten_square hg
  exact QR3.G10NoPlane.theorem_D A hp hs

end PU2
