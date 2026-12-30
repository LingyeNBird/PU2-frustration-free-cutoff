module

public import PU2.QutritRank3G10NoPlaneAffineWitness
public import PU2.QutritRank3G10NoPlaneAffineChart

@[expose] public section


/-!
# Two coefficients of the fixed-target identity

When P₁ and Q₂ are fixed, the row of (112) at e₂ is enough.
We evaluate on inputs with u = 0 and v successively equal to e₁
and e₂. The balance equation determines the required projection
of n. The projection of m cancels in both equations, so we need
no preferred choice of the other coordinates of the lifts.

All scalars here use the chart (117). In particular, the constant
k is the product of the two rescaled affine coordinates.
-/

namespace PU2.QR3.G10NoPlane
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z : V}

namespace Split

/-- Projected row with v = e₁. -/
def firstRow (B D p s M : ℂ) (w ν : Tri) : ℂ :=
  let r := w.1
  let t := w.2.1
  let u := w.2.2
  ν.2.1 * (u*(s-p)-B*t) -
  ν.1 * (r*B+D*u) +
  ν.2.2 * (u*M+r*B+B*t+D*u)

/-- Projected row with v = e₂. Here c and d are the unscaled
matrix entries and j and s the two rescaled conic parameters. -/
def secondRow (B D q c d j s M : ℂ) (w ν : Tri) : ℂ :=
  let r := w.1
  let t := w.2.1
  let u := w.2.2
  ν.2.1 * (u*(1-s*q)+B*t*s*c) -
  ν.1 * (-r*s*B*c+D*u*s*d) +
  ν.2.2 * (u*M-r*j*B*c+B*t*s*d-D*u*s*c)

variable {A : Split h z} (x : A.Input) (w ν : Tri)

lemma projected_diff (p u v : Bi) : dot p (u-v) = dot p u - dot p v := by
  simp only [dot,Prod.fst_sub,Prod.snd_sub]
  ring

lemma projected_neg (p v : Bi) : dot p (-v) = -dot p v := by
  simp only [dot,Prod.fst_neg,Prod.snd_neg]
  ring

lemma eval_first (s : ℂ) (h₀ : A.Normal) (hu : x.u = 0) (hv : x.v = e₁)
    (hn : dot (1,s) x.n = -A.B) :
    dot (1,s) (A.T w ν x) =
      firstRow A.B A.D A.p s (dot (1,s) x.m) w ν := by
  simp only [T,dot_add,projected_diff,dot_smul,hu,hv,hn,L,R,projected_neg]
  simp only [dot,E,F,G,e₁,Prod.fst_zero,Prod.snd_zero,h₀.1,h₀.2,firstRow]
  ring

lemma eval_second (j s : ℂ) (hu : x.u = 0) (hv : x.v = e₂)
    (hn : dot (1,s) x.n = j*A.B*A.c) :
    dot (1,s) (A.T w ν x) =
      secondRow A.B A.D A.q A.c A.d j s (dot (1,s) x.m) w ν := by
  simp only [T,dot_add,projected_diff,dot_smul,hu,hv,hn,L,R,projected_neg]
  simp only [dot,E,F,G,e₂,Prod.fst_zero,Prod.snd_zero,secondRow]
  ring

namespace Standard
variable (S : A.Standard)

lemma l_balance (u : Bi) :
    dot A.l₂ u = S.chart.l*dot (1,S.chart.d) u ∧
    dot A.l₁ u = -S.chart.l*dot (1,S.chart.c) u := by
  obtain ⟨ha,hb,hc,hd,hB,hD,_,_⟩ := S.fields
  have hk := S.chart.hk
  dsimp only [dot,l₁,l₂]
  rw [ha,hb,hc,hd,hB,hD]
  constructor <;> field_simp
  ring

lemma projected_balance :
    dot (1,S.chart.d) x.n = -dot (1,S.chart.c) (A.R x.u x.v) := by
  apply mul_left_cancel₀ S.chart.hl
  rw [← (S.l_balance _).1,x.right,(S.l_balance _).2,neg_mul,mul_neg]

lemma first_n (hu : x.u = 0) (hv : x.v = e₁) :
    dot (1,S.chart.d) x.n = -A.B := by
  rw [S.projected_balance x,hu,hv]
  simp only [R,projected_diff,projected_neg,dot_smul]
  simp only [dot,G,E,e₁,
    Prod.fst_zero,Prod.snd_zero,S.toNormal.1]
  ring

lemma second_n (hu : x.u = 0) (hv : x.v = e₂) :
    dot (1,S.chart.d) x.n = S.chart.c*A.B*A.c := by
  rw [S.projected_balance x,hu,hv]
  simp only [R,projected_diff,projected_neg,dot_smul]
  simp only [dot,G,E,e₂,
    Prod.fst_zero,Prod.snd_zero]
  ring

lemma fixed_fst (hq : A.move A.Q₂ = A.Q₂) : A.next₂.1 = S.chart.d := by
  have hb : A.b ≠ 0 := by rw [S.toNormal.2]; exact one_ne_zero
  rw [← A.move_Q₂ hb,hq]
  exact congrArg Prod.fst S.q₂

end Standard
end Split

namespace Chart
open Split
variable (S : Chart)

/-- Coordinates of the binary quadratic and of the two targets
after imposing T P₁ = P₁. -/
def baseQuad : Tri := (S.c*S.d/S.k^2,-(S.c+S.d)/S.k,1)

def fixedQuad : Tri :=
  ((S.c-S.d)*(S.k*S.c*S.d*S.l+S.k*S.d+S.c^2)/S.k^3,
   -(S.c-S.d)*(S.k*S.c*S.l+S.k*S.d*S.l+S.k+S.c)/S.k^2,
   S.l*(S.c-S.d))

def firstTriple : Tri :=
  ((S.c-S.l*(S.c-1)*(S.k+S.c))/S.k,
   (S.k*S.c-S.l*(S.c-1)*(S.k*S.d+S.c^2))/S.k^2,
   S.c/S.k)

def secondTriple : Tri :=
  ((S.d-S.l*(S.d-1)*(S.k+S.d))/S.k,
   S.d*(S.k-S.l*(S.d-1)*(S.k+S.c))/S.k^2,
   S.d/S.k)

def rowX (m : ℂ) :=
  firstRow (S.k*S.l) S.l (1+S.l*(1-S.k)) S.d m

def rowY (m : ℂ) :=
  secondRow (S.k*S.l) S.l ((S.k+S.l*(S.c-S.d*S.k))/S.k)
    (-S.c/S.k) (S.d/S.k) S.c S.d m

/-- Evaluate the difference of the two sides of (112). -/
def difference (f : Tri → Tri → ℂ) : ℂ :=
  S.d/S.k * f S.fixedQuad S.firstTriple -
  S.l*(S.c-S.d)*S.c/S.k * f S.baseQuad S.secondTriple

/-- The numerator remaining after removal of the two nonzero
squares. The parameter l occurs only linearly. -/
def obstruction : ℂ :=
  S.l*(S.k^2*(S.d-1) + S.k*S.c*S.d*(S.c-1) +
    S.k*S.d*(S.d-1) + S.c^2*S.d*(S.c-1)) +
  (S.k+S.c^2)*S.d*(S.d-1)

set_option maxHeartbeats 2500000 in
lemma first_factor (m : ℂ) :
    S.difference (S.rowX m) =
      -(S.l^2*(S.c-S.d)^2)*S.obstruction/S.k^3 := by
  have hk := S.hk
  dsimp only [difference,rowX,firstRow,baseQuad,fixedQuad,firstTriple,
    secondTriple,obstruction]
  field_simp
  ring

set_option maxHeartbeats 1200000 in
lemma second_factor (m : ℂ) (hd : S.d = 1) (hk : S.k = -S.c) :
    S.difference (S.rowY m) =
      -S.l*(S.c-1)^3*(S.c*S.l^2-S.l^2+1)/S.c^2 := by
  have hc := S.hc
  dsimp only [difference,rowY,secondRow,baseQuad,fixedQuad,firstTriple,secondTriple]
  rw [hd,hk]
  field_simp
  ring

lemma reduced_obstruction (he : S.obstruction = 0)
    (hx : S.l*(S.k+S.d) = -S.d) : S.k = -(S.c*S.d) := by
  have h₀ : S.c*S.d*(S.d-S.c)*(S.k+S.c*S.d) = 0 := by
    unfold obstruction at he
    linear_combination (S.k+S.d)*he -
      (S.k^2*(S.d-1) + S.k*S.c*S.d*(S.c-1) +
        S.k*S.d*(S.d-1) + S.c^2*S.d*(S.c-1))*hx
  have hn := mul_ne_zero (mul_ne_zero S.hc S.hd) (sub_ne_zero.mpr S.ne.symm)
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h₀).resolve_left hn)

/-- The two translation equations and the first coefficient exclude
distinct fixed points P₁ and Q₂. -/
lemma forced_collision (hp : S.T S.P₁ = S.P₁) (hq : S.T S.Q₂ = S.Q₂)
    (he : S.obstruction = 0) : S.d = 1 := by
  by_contra hd
  obtain ⟨hx,hy⟩ := S.fixed_forces hp hq hd
  have hk := S.reduced_obstruction he hx
  rw [hk] at hx hy
  have h₁ : S.l*(1-S.c) = -1 := by
    apply mul_left_cancel₀ S.hd
    linear_combination hx
  have h₂ : S.l*(1-S.d) = -1 := by
    apply mul_left_cancel₀ (mul_ne_zero S.hc S.hd)
    linear_combination hy
  exact S.ne (mul_left_cancel₀ S.hl (by linear_combination h₂ - h₁))

lemma forced_constant (hd : S.d = 1) (he : S.obstruction = 0) :
    S.k = -S.c := by
  have hc : S.c ≠ 1 := fun h => S.ne (h.trans hd.symm)
  have hz : S.l*S.c*(S.c-1)*(S.k+S.c) = 0 := by
    unfold obstruction at he
    rw [hd] at he
    linear_combination he
  have hn := mul_ne_zero (mul_ne_zero S.hl S.hc) (sub_ne_zero.mpr hc)
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hz).resolve_left hn)

end Chart

/-!
## Return to the input space

The normalized triples and the weights are established separately
so both evaluations use exactly the same target and scale.
-/
namespace Split.Standard
variable {A : Split h z} (S : A.Standard)

lemma binary_chart : A.binaryQuad = S.chart.baseQuad := by
  obtain ⟨ha,hb,hc,hd,_⟩ := S.fields
  have hk := S.chart.hk
  unfold binaryQuad Chart.baseQuad
  rw [ha,hb,hc,hd]
  apply Prod.ext
  · dsimp only
    field_simp
  · apply Prod.ext <;> dsimp only <;> field_simp
    ring

lemma coefficient_chart (hp : A.move A.P₁ = A.P₁) :
    A.c*A.p-A.a*A.q =
      1-S.chart.c/S.chart.k+S.chart.l*(S.chart.c-S.chart.d) := by
  obtain ⟨ha,_,hc,_,_,_,h₁,h₂⟩ := S.fields
  obtain ⟨h₃,h₄⟩ := S.chart.shift_fixed (S.mp₁₁.mp hp)
  have hk := S.chart.hk
  rw [ha,hc,h₁,h₂,h₃,h₄]
  field_simp
  ring

set_option maxHeartbeats 600000 in
lemma pencil_chart (hp : A.move A.P₁ = A.P₁) :
    A.pencil₁ e₂ = S.chart.fixedQuad := by
  obtain ⟨ha,hb,hc,hd,_⟩ := S.fields
  have hk := S.chart.hk
  rw [pencil₁,S.binary_chart,S.coefficient_chart hp,gamma₁,ha,hb,hc,hd]
  simp only [Chart.baseQuad,Chart.fixedQuad,e₂,mul_zero,mul_one,zero_add,one_smul]
  apply Prod.ext
  · simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    field_simp
    ring
  · apply Prod.ext <;> simp only [Prod.snd_add,Prod.fst_add,
      Prod.smul_snd,Prod.smul_fst,smul_eq_mul] <;> field_simp <;> ring

lemma first_chart (hp : A.move A.P₁ = A.P₁) :
    A.con e₁ = S.chart.firstTriple := by
  obtain ⟨ha,hb,hc,hd,hB,hD,h₁,h₂⟩ := S.fields
  obtain ⟨h₃,h₄⟩ := S.chart.shift_fixed (S.mp₁₁.mp hp)
  have hk := S.chart.hk
  rw [A.con_e₁,Xc,Yc,ha,hb,hc,hd,hB,hD,h₁,h₂,h₃,h₄]
  unfold Chart.firstTriple
  apply Prod.ext
  · dsimp only
    field_simp
    ring
  · apply Prod.ext <;> dsimp only <;> field_simp
    ring

lemma second_chart (hp : A.move A.P₁ = A.P₁) :
    A.con e₂ = S.chart.secondTriple := by
  obtain ⟨ha,hb,hc,hd,hB,hD,h₁,h₂⟩ := S.fields
  obtain ⟨h₃,h₄⟩ := S.chart.shift_fixed (S.mp₁₁.mp hp)
  have hk := S.chart.hk
  rw [A.con_e₂,Xc,Yc,ha,hb,hc,hd,hB,hD,h₁,h₂,h₃,h₄]
  unfold Chart.secondTriple
  apply Prod.ext
  · dsimp only
    field_simp
    ring
  · apply Prod.ext <;> dsimp only <;> field_simp
    ring

lemma fixed_weight :
    -A.B*A.delta*A.c =
      S.chart.l*(S.chart.c-S.chart.d)*S.chart.c/S.chart.k := by
  obtain ⟨ha,hb,hc,hd,hB,_⟩ := S.fields
  have hk := S.chart.hk
  rw [delta,ha,hb,hc,hd,hB]
  field_simp
  ring

lemma difference_zero (H : Hard h) (hg : A.good₁) (h₂ : ¬ A.good₂)
    (hp : A.move A.P₁ = A.P₁) (hq : A.move A.Q₂ = A.Q₂)
    (x : A.Input) {f : Tri → Tri → ℂ}
    (he : ∀ w ν, dot (1,S.chart.d) (A.T w ν x) = f w ν) :
    S.chart.difference f = 0 := by
  have hh := A.first_identity H hg h₂ x
  rw [S.fixed_fst hq,target₁,fixed,he,he,S.fixed_weight,
    S.pencil_chart hp,S.binary_chart,S.first_chart hp,S.second_chart hp] at hh
  obtain ⟨_,_,_,hd,_⟩ := S.fields
  rw [hd] at hh
  exact sub_eq_zero.mpr hh

lemma first_test (hp : A.move A.P₁ = A.P₁)
    (x : A.Input) (hu : x.u = 0) (hv : x.v = e₁) (w ν : Tri) :
    dot (1,S.chart.d) (A.T w ν x) =
      S.chart.rowX (dot (1,S.chart.d) x.m) w ν := by
  obtain ⟨_,_,_,_,hB,hD,h₁,_⟩ := S.fields
  rw [eval_first x w ν _ S.toNormal hu hv (S.first_n x hu hv),hB,hD,h₁,
    (S.chart.shift_fixed (S.mp₁₁.mp hp)).1]
  rfl

lemma second_test (hp : A.move A.P₁ = A.P₁)
    (x : A.Input) (hu : x.u = 0) (hv : x.v = e₂) (w ν : Tri) :
    dot (1,S.chart.d) (A.T w ν x) =
      S.chart.rowY (dot (1,S.chart.d) x.m) w ν := by
  obtain ⟨_,_,hc,hd,hB,hD,_,h₂⟩ := S.fields
  rw [eval_second x w ν S.chart.c _ hu hv (S.second_n x hu hv),hB,hD,h₂,hc,hd,
    (S.chart.shift_fixed (S.mp₁₁.mp hp)).2]
  rfl

/-- The fixed alignment forces the linear obstruction to vanish,
including when the two prescribed fixed points coincide. -/
lemma first_obstruction (H : Hard h) (hg : A.good₁) (h₂ : ¬ A.good₂)
    (hp : A.move A.P₁ = A.P₁) (hq : A.move A.Q₂ = A.Q₂) :
    S.chart.obstruction = 0 := by
  obtain ⟨x,hu,hv⟩ := A.lift_uv 0 e₁
  have he := S.difference_zero H hg h₂ hp hq x (S.first_test hp x hu hv)
  rw [S.chart.first_factor] at he
  have h₀ := div_eq_zero_iff.mp he
  have h₁ := h₀.resolve_right (pow_ne_zero _ S.chart.hk)
  exact (mul_eq_zero.mp h₁).resolve_left (neg_ne_zero.mpr
    (mul_ne_zero (pow_ne_zero _ S.chart.hl) (pow_ne_zero _ (sub_ne_zero.mpr S.chart.ne))))

/-- The other input direction gives a unit eigenvalue condition
in the coincident case. -/
lemma second_obstruction (H : Hard h) (hg : A.good₁) (h₂ : ¬ A.good₂)
    (hp : A.move A.P₁ = A.P₁) (hq : A.move A.Q₂ = A.Q₂)
    (hd : S.chart.d = 1) (hk : S.chart.k = -S.chart.c) :
    S.chart.l^2*(1-S.chart.c) = 1 := by
  obtain ⟨x,hu,hv⟩ := A.lift_uv 0 e₂
  have he := S.difference_zero H hg h₂ hp hq x (S.second_test hp x hu hv)
  rw [S.chart.second_factor _ hd hk] at he
  have h₀ := (div_eq_zero_iff.mp he).resolve_right (pow_ne_zero _ S.chart.hc)
  have hc : S.chart.c ≠ 1 := fun h => S.chart.ne (h.trans hd.symm)
  have h₁ := (mul_eq_zero.mp h₀).resolve_left (mul_ne_zero (neg_ne_zero.mpr S.chart.hl)
    (pow_ne_zero _ (sub_ne_zero.mpr hc)))
  linear_combination -h₁

end Split.Standard

end
end PU2.QR3.G10NoPlane
