module

public import PU2.QutritRank3G10NoPlaneDoubleSix

@[expose] public section


/-!
# Polynomial rows at a double binary edge

The two inner columns are written as C + k H and H. Subtracting k H
before applying the last adjugate separates the parameter dependence
from the six input coordinates. At the binary source the rows factor
through a single middle contraction. The value and derivative modes
of the other test are retained separately.
-/

namespace PU2.QR3.G10NoPlane
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z : V}

namespace DoubleChart
variable (A : DoubleChart h z)

def ell := A.k - A.p + A.r*A.t
def rate (i j : Bi) := i.1*A.wy j - i.2*A.wx j

def u (x : Six) := extB x.1
def v (x : Six) := extB x.2.1

def C (i j : Bi) (x : Six) : Letter :=
  A.wz j • ((A.r*i.2) • u x + (A.ell*i.2) • v x +
    (A.r*i.1+A.k*i.2) • (A.d • v x + A.letterQ x)) +
    (A.r*A.rate i j) • (A.d • u x + A.letterP x)

def H (i j : Bi) (x : Six) : Letter :=
  -(A.wz j • ((A.r*i.1+A.k*i.2) • u x + i.2 • v x)) +
    A.rate i j • (A.ell • u x - A.d • v x - A.letterQ x)

lemma JK (x : Six) :
    A.r • A.letterJ x = (A.k-A.p) • u x - A.d • v x - A.letterQ x :=
  smul_inv_smul₀ A.rn _

lemma innerH (i j : Bi) (x : Six) : A.inner₂ i j x = A.H i j x := by
  unfold inner₂ H kX kY hX hY letterK rate ell u v
  have he := A.JK x
  unfold u v at he
  linear_combination (norm := module) (i.1*A.wy j-i.2*A.wx j) • he

lemma innerC (i j : Bi) (x : Six) : A.inner₁ i j x = A.C i j x + A.k • A.H i j x := by
  unfold inner₁ C H kX kY hX hY letterK rate ell u v d
  have he := A.JK x
  unfold u v d at he
  linear_combination (norm := module)
    (-i.2*A.wy j + A.k*(i.1*A.wy j-i.2*A.wx j)) • he

def output (i : Bi) (c h : Letter) : Bi :=
  nz i • A.firstOut c - A.ny i • A.lastOut c +
    (A.k*nz i - A.ny i) • A.firstOut h + (A.r*A.nx i) • A.lastOut h

lemma test_eq (i j : Bi) (x : Six) :
    A.test i j x = A.output i (A.C i j x) (A.H i j x) := by
  rw [test,A.innerC,A.innerH]
  simp only [emit,output,map_sub,map_add,map_smul]
  module

lemma ny_eq (i : Bi) :
    A.ny i = -A.r*i.1^2 - A.ell*i.1*i.2 + A.d*i.2^2 := by
  unfold ny ell d
  ring

def target : Letter := (-A.t,-A.d,1)
def speed : Letter := (1/A.r,-A.t-A.k/A.r+A.p/A.r,0)
def line : Bi := (A.p-A.r*A.t,1)

lemma speed_P : A.letterP derMode = A.speed := by
  simp only [letterP,px,py,qx,derMode,Prod.fst_zero,Prod.snd_zero,speed]
  ext <;> ring

lemma target_out : A.firstOut A.target = A.line ∧ A.lastOut A.target = 0 := by
  rw [A.firstOut_apply,A.lastOut_apply]
  simp only [target,line,d]
  constructor <;> ext <;> simp <;> ring

lemma speed_out :
    A.firstOut A.speed = (1,0) ∧ A.r • A.lastOut A.speed = A.line := by
  have hr := A.rn
  rw [A.firstOut_apply,A.lastOut_apply]
  simp only [speed,line,Prod.smul_mk,smul_eq_mul]
  constructor <;> ext <;> first | ring1 | (field_simp; ring)

lemma val_C (i j : Bi) : A.C i j valMode = (A.r*A.rate i j) • A.target := by
  rw [C,A.val_P,A.val_Q]
  simp [u,v,extB,valMode,target]

lemma val_H (i j : Bi) : A.H i j valMode = 0 := by
  rw [H,A.val_Q]
  simp [u,v,extB,valMode]

lemma der_C (i j : Bi) : A.C i j derMode =
    (A.wz j*(A.r*i.1+A.k*i.2)) • A.target + (A.r*A.rate i j) • A.speed := by
  rw [C,A.speed_P,A.der_Q]
  simp only [show u derMode = 0 by rfl, show v derMode = 0 by rfl,smul_zero,zero_add,target]
  module

lemma der_H (i j : Bi) : A.H i j derMode = -(A.rate i j • A.target) := by
  rw [H,A.der_Q]
  simp [u,v,extB,derMode,target]

lemma val_test (i j : Bi) : A.test i j valMode = (-A.r*i.2^2*A.rate i j) • A.line := by
  rw [A.test_eq,A.val_C,A.val_H]
  simp only [output,map_smul,map_zero,A.target_out.1,A.target_out.2,nz]
  module

lemma der_test (i j : Bi) : A.test i j derMode =
    i.2^2 • ((A.k*A.rate i j - (A.r*i.1 + A.k*i.2)*A.wz j) • A.line -
      (A.r*A.rate i j) • ((1,0) : Bi)) := by
  rw [A.test_eq,A.der_C,A.der_H]
  simp only [output,map_smul,map_neg,map_add,A.speed_out.1,A.target_out.1,A.target_out.2,nz]
  linear_combination (norm := module) -(A.ny i * A.rate i j) • A.speed_out.2

lemma independent_modes (i j : Bi) (hi : i.2 ≠ 0) (hr : A.rate i j ≠ 0) :
    wedge (A.test i j valMode) (A.test i j derMode) ≠ 0 := by
  rw [A.val_test,A.der_test,wedge_smul_left,wedge_smul_right]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr A.rn) (pow_ne_zero _ hi)) hr)
    (mul_ne_zero (pow_ne_zero _ hi) ?_)
  have he (s t : ℂ) : wedge A.line (s • A.line - t • ((1,0) : Bi)) = t := by
    simp only [line,wedge,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
    ring
  rw [he]
  exact mul_ne_zero A.rn hr

def Bmat (y : Bi) : Bi := ((A.r*A.t + A.k*A.d)*y.1 + A.d*y.2,A.d*y.1-y.2)
def middle (j : Bi) (x : Six) : Bi := A.wy j • x.1 + A.wz j • x.2.1

lemma C0 (j : Bi) (x : Six) : A.C ax j x =
    A.r • (A.wz j • (A.d • v x + A.letterQ x) + A.wy j • (A.d • u x + A.letterP x)) := by
  simp only [C,ax,rate]
  module

lemma H0 (j : Bi) (x : Six) : A.H ax j x =
    -((A.r*A.wz j) • u x) + A.wy j • (A.ell • u x - A.d • v x - A.letterQ x) := by
  simp only [H,ax,rate]
  module

lemma output0 (c h : Letter) :
    A.output ax c h = A.r • (A.lastOut c + A.firstOut h) := by
  simp only [output,ax,nz,nx,ny]
  module

lemma out_Q (x : Six) : A.lastOut (A.letterQ x) =
    A.firstOut (u x) + A.t • A.firstOut (v x) - ((0,x.2.1.2) : Bi) := by
  rw [A.lastOut_apply,A.firstOut_apply,A.firstOut_apply]
  simp only [letterQ,qx,qy,u,v,extB]
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_sub,Prod.snd_sub,smul_eq_mul] <;> ring

lemma out_P (x : Six) : A.r • A.lastOut (A.letterP x) =
    (A.p-A.k) • A.firstOut (u x) + A.d • A.firstOut (v x) + A.firstOut (A.letterQ x) -
      A.r • ((0,x.1.2) : Bi) := by
  have hr := A.rn
  simp only [A.lastOut_apply,A.firstOut_apply,letterP,letterQ,qx,px,py,u,v,extB]
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_sub,Prod.snd_sub,smul_eq_mul] <;> field_simp <;> ring

lemma Bmat_ext (x : Bi) : A.Bmat x =
    A.t • A.firstOut (extB x) + A.d • A.lastOut (extB x) - ((0,x.2) : Bi) := by
  rw [A.firstOut_apply,A.lastOut_apply]
  apply Prod.ext <;> simp only [extB,Bmat,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_sub,Prod.snd_sub,smul_eq_mul] <;> ring

lemma Bmat_mid (j : Bi) (x : Six) :
    A.Bmat (A.middle j x) = A.wy j • A.Bmat x.1 + A.wz j • A.Bmat x.2.1 := by
  apply Prod.ext <;> simp only [Bmat,middle,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

/-- Formula (40), with no determinant cancellation at the root. -/
lemma at_source (j : Bi) (x : Six) :
    A.test ax j x = A.r^2 • A.Bmat (A.middle j x) := by
  rw [A.test_eq,A.output0,A.C0,A.H0,A.Bmat_mid,A.Bmat_ext,A.Bmat_ext]
  simp only [map_smul,map_add,map_sub,map_neg,A.out_Q,ell,u,v]
  have he := A.out_P x
  unfold u v at he
  linear_combination (norm := module) (A.r*A.wy j) • he

lemma mid_onto {j : Bi} (hj : A.wy j ≠ 0 ∨ A.wz j ≠ 0) : Function.Surjective (A.middle j) := by
  intro w
  rcases hj with hy|hz
  · exact ⟨((A.wy j)⁻¹ • w,0,0),by simp [middle,smul_inv_smul₀ hy]⟩
  · exact ⟨(0,(A.wz j)⁻¹ • w,0),by simp [middle,smul_inv_smul₀ hz]⟩

lemma mat_surj (hd : A.disc ≠ 0) : Function.Surjective A.Bmat := by
  intro w
  let c := (w.1 + A.d*w.2)/A.disc
  refine ⟨(c,A.d*c-w.2),?_⟩
  have he : c*A.disc = w.1+A.d*w.2 := div_mul_cancel₀ _ hd
  unfold disc at he
  apply Prod.ext <;> dsimp only [Bmat]
  · linear_combination he
  · ring

lemma row_surj {j : Bi} (hj : A.wy j ≠ 0 ∨ A.wz j ≠ 0) (hd : A.disc ≠ 0) :
    Function.Surjective (A.test ax j) := by
  intro w
  obtain ⟨v,hv⟩ := A.mat_surj hd ((A.r^2)⁻¹ • w)
  obtain ⟨x,hx⟩ := A.mid_onto hj v
  exact ⟨x,by rw [A.at_source,hx,hv,smul_inv_smul₀ (pow_ne_zero _ A.rn)]⟩

lemma zero_modes (j : Bi) : A.test ax j valMode = 0 ∧ A.test ax j derMode = 0 := by
  rw [A.val_test,A.der_test]
  simp [ax]

def Aligned : Prop := A.p = 0 ∧ A.q = 0

lemma separating (hn : ¬ A.Aligned) :
    ∃ j : Bi, j.2 ≠ 0 ∧ A.rate j ax ≠ 0 ∧ (A.wy j ≠ 0 ∨ A.wz j ≠ 0) := by
  by_cases hp : A.p = 0
  · have hq : A.q ≠ 0 := fun he => hn ⟨hp,he⟩
    refine ⟨(1,1),one_ne_zero,?_,Or.inr ?_⟩
    · simpa [rate,ax,wx,wy,hp] using mul_ne_zero A.rn hq
    · simpa [wz] using A.rn
  exact ⟨by',one_ne_zero,by simpa [by',rate,ax,wx,wy] using hp,Or.inl (by simp [by',wy])⟩

lemma good (hf : A.Fails) (hd : A.disc ≠ 0) : A.Aligned := by
  by_contra hn
  obtain ⟨j,hj,hr,hw⟩ := A.separating hn
  obtain ⟨h₀,h₁⟩ := A.zero_modes j
  exact A.independent_modes _ _ hj hr ((hf ax j).minor (A.row_surj hw hd) _ _ h₀ h₁)


/-- Coefficients in the transverse parameter at a. -/
def C1 (j : Bi) (x : Six) : Letter :=
  A.wz j • (A.r • u x + A.ell • v x + A.k • (A.d • v x + A.letterQ x)) -
    (A.r*A.wx j) • (A.d • u x + A.letterP x)

def H1 (j : Bi) (x : Six) : Letter :=
  -(A.wz j • (A.k • u x + v x)) -
    A.wx j • (A.ell • u x - A.d • v x - A.letterQ x)

lemma C_line (s : ℂ) (j : Bi) (x : Six) :
    A.C (1,s) j x = A.C ax j x + s • A.C1 j x := by
  simp only [C,ax,C1,rate]
  module

lemma H_line (s : ℂ) (j : Bi) (x : Six) :
    A.H (1,s) j x = A.H ax j x + s • A.H1 j x := by
  simp only [H,ax,H1,rate]
  module

def velocity (j : Bi) (x : Six) :=
  A.ell • (A.lastOut (A.C ax j x) + A.firstOut (A.H ax j x)) +
  A.r • (A.lastOut (A.C1 j x) + A.firstOut (A.H1 j x) + A.lastOut (A.H ax j x))

def second (j : Bi) (x : Six) :=
  -A.firstOut (A.C ax j x) - A.d • A.lastOut (A.C ax j x) +
  A.ell • A.lastOut (A.C1 j x) - (A.k + A.d) • A.firstOut (A.H ax j x) +
  A.ell • A.firstOut (A.H1 j x) + (A.r*A.t) • A.lastOut (A.H ax j x) +
  A.r • A.lastOut (A.H1 j x)

def third (j : Bi) (x : Six) :=
  -A.firstOut (A.C1 j x) - A.d • A.lastOut (A.C1 j x) -
  (A.k + A.d) • A.firstOut (A.H1 j x) + (A.r*A.t) • A.lastOut (A.H1 j x)

lemma transverse (s : ℂ) (j : Bi) (x : Six) :
    A.test (1,s) j x = A.test ax j x + s • A.velocity j x +
      s^2 • A.second j x + s^3 • A.third j x := by
  rw [A.test_eq,A.test_eq ax,A.output0,C_line,H_line]
  simp only [output,A.ny_eq,velocity,second,third,nx,nz,map_add,map_smul]
  module

def tangent (w : Bi) := A.ell • A.lastOut (extB w) - A.firstOut (extB w)

lemma tangent_mid (j : Bi) (x : Six) :
    A.tangent (A.middle j x) =
      A.wy j • A.tangent x.1 + A.wz j • A.tangent x.2.1 := by
  simp only [tangent,A.firstOut_apply,A.lastOut_apply,middle,extB]
  apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,
    Prod.snd_add,Prod.fst_sub,Prod.snd_sub,smul_eq_mul] <;> ring

lemma vel₀ (j : Bi) (x : Six) :
    A.lastOut (A.C ax j x) + A.firstOut (A.H ax j x) =
    A.r • A.Bmat (A.middle j x) := by
  have he := A.at_source j x
  rw [A.test_eq,A.output0,pow_two,← smul_smul] at he
  exact smul_right_injective _ A.rn he

lemma vel₁ (j : Bi) (x : Six) :
    A.lastOut (A.C1 j x) + A.firstOut (A.H1 j x) + A.lastOut (A.H ax j x) =
      A.tangent (A.middle j x) + (A.k*A.wz j-A.wy j) • A.Bmat x.2.1 -
      (A.r*A.wx j) • A.Bmat x.1 := by
  rw [C1,H1,A.H0,A.tangent_mid,A.Bmat_ext,A.Bmat_ext]
  simp only [map_add,map_sub,map_neg,map_smul,A.out_Q,tangent,ell,u,v]
  have he := A.out_P x
  unfold u v at he
  linear_combination (norm := module) (-A.wx j) • he

lemma velocity_eq (j : Bi) (x : Six) :
    A.velocity j x =
      A.ell • A.r • A.Bmat (A.middle j x) +
      A.r • (A.tangent (A.middle j x) + (A.k*A.wz j-A.wy j) • A.Bmat x.2.1 -
        (A.r*A.wx j) • A.Bmat x.1) := by
  rw [velocity,A.vel₀,A.vel₁]

def contact := (2*A.d+A.k)*A.ell-A.r

lemma bad_row (hd : A.disc = 0) (w : Bi) : (A.Bmat w).1 + A.d*(A.Bmat w).2 = 0 := by
  unfold disc at hd
  simp only [Bmat]
  linear_combination w.1 * hd

lemma tangent_row (w : Bi) :
    (A.tangent w).1+A.d*(A.tangent w).2 =
      A.contact*w.1 - A.ell*(A.Bmat w).2 := by
  simp only [tangent,A.firstOut_apply,A.lastOut_apply,extB,contact,Bmat,
    Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
  ring

lemma bad_velocity (hd : A.disc = 0) (j : Bi) (x : Six) :
    (A.velocity j x).1 + A.d*(A.velocity j x).2 =
      A.r*(A.contact*(A.middle j x).1 - A.ell*(A.Bmat (A.middle j x)).2) := by
  rw [A.velocity_eq,← A.tangent_row]
  simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,Prod.fst_sub,
    Prod.snd_sub,smul_eq_mul]
  linear_combination A.ell*A.r * A.bad_row hd (A.middle j x) +
    A.r*(A.k*A.wz j-A.wy j) * A.bad_row hd x.2.1 -
    A.r*(A.r*A.wx j) * A.bad_row hd x.1

end DoubleChart

end
end PU2.QR3.G10NoPlane
