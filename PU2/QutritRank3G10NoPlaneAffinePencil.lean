module

public import PU2.QutritRank3G10NoPlaneModelsRows
public import PU2.QutritRank3G10NoPlaneModelsPencil

@[expose] public section


/-!
# Division at a fixed binary target

In the split chart the homogeneous binary target equation is h = xy.
The first pair at a target is the map L applied to the successor
conic. The other pair admits exact division by the common parameter
and becomes linear. Both identities hold before restricting to the
six input coordinates.
-/

namespace PU2.QR3.G10NoPlane
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z : V}

namespace Split
open Filter
variable (A : Split h z)

def e₁ : Bi := (1,0)
def e₂ : Bi := (0,1)

/-- Bilinearity of the row in the quadratic weight and the physical column. -/
def operator (x : A.Input) : Tri →ₗ[ℂ] Tri →ₗ[ℂ] Bi :=
  LinearMap.mk₂ ℂ (fun q ν => A.T q ν x)
    (fun _ _ _ => A.T_add_left _ _ _ _)
    (fun _ _ _ => A.T_scale_left _ _ _ _)
    (fun _ _ _ => A.T_add_right _ _ _ _)
    (fun _ _ _ => A.T_scale_right _ _ _ _)

lemma operator_apply (x : A.Input) (q ν : Tri) : A.operator x q ν = A.T q ν x := rfl

lemma T_curve {q ν : ℂ → Tri} (hq : Curve q) (hn : Curve ν) (x : A.Input) :
    Curve fun t => A.T (q t) (ν t) x :=
  Curve.bilinear (A.operator x) hq hn

lemma T_jet {q ν : ℂ → Tri} {q₀ q₁ n₀ n₁ : Tri}
    (hq : Jet q q₀ q₁) (hn : Jet ν n₀ n₁) (x : A.Input) :
    Jet (fun t => A.T (q t) (ν t) x) (A.T q₀ n₀ x)
      (A.T q₁ n₀ x + A.T q₀ n₁ x) := by
  have hc := hn.curve
  obtain ⟨f,hf,rfl,hq⟩ := hq
  obtain ⟨g,hg,rfl,hn⟩ := hn
  refine ⟨_,(A.T_curve hf hc x).add (A.T_curve (Curve.const q₀) hg x),?_,?_⟩
  · rw [hn,zero_smul,add_zero]
  intro t
  dsimp only
  rw [hq,A.T_add_left,A.T_scale_left,hn,A.T_add_right]
  simp only [A.T_add_right,A.T_scale_right]
  module

lemma iX_curve {i : ℂ → Bi} (hi : Curve i) : Scalar fun t => A.iX (i t) :=
  ((Scalar.const A.a).mul (Model.fst_param hi)).add ((Scalar.const A.b).mul (Model.snd_param hi))

lemma iY_curve {i : ℂ → Bi} (hi : Curve i) : Scalar fun t => A.iY (i t) :=
  ((Scalar.const A.c).mul (Model.fst_param hi)).add ((Scalar.const A.d).mul (Model.snd_param hi))

lemma con_curve {i : ℂ → Bi} (hi : Curve i) : Curve fun t => A.con (i t) := by
  have hx := A.iX_curve hi
  have hy := A.iY_curve hi
  have h₁ := (((Scalar.const (A.a*A.B)).mul (hy.pow 2)).add
    ((Scalar.const (A.b*A.D)).mul (hx.pow 2))).add (((Scalar.const A.p).mul hx).mul hy)
  have h₂ := (((Scalar.const (A.c*A.B)).mul (hy.pow 2)).add
    ((Scalar.const (A.d*A.D)).mul (hx.pow 2))).add (((Scalar.const A.q).mul hx).mul hy)
  exact Model.paired (Curve.of_fun h₁) (curve_two h₂ (hx.mul hy))

lemma col_curve {i : ℂ → Bi} (hi : Curve i) : Curve fun t => A.col (i t) := by
  have hx := Model.fst_param hi
  have hy := Model.snd_param hi
  have h₁ := (((Scalar.const (A.a*A.D)).mul (hy.pow 2)).add
    ((Scalar.const (A.b*A.B)).mul (hx.pow 2))).add (((Scalar.const A.p).mul hx).mul hy)
  have h₂ := (((Scalar.const (A.c*A.D)).mul (hy.pow 2)).add
    ((Scalar.const (A.d*A.B)).mul (hx.pow 2))).add (((Scalar.const A.q).mul hx).mul hy)
  exact Model.paired (Curve.of_fun h₁) (curve_two h₂ (hx.mul hy))

lemma quad_curve {i : ℂ → Bi} {w : ℂ → Tri} (hi : Curve i) (hw : Curve w) :
    Curve fun t => A.quad (i t) (w t) := by
  have hx := A.iX_curve hi
  have hy := A.iY_curve hi
  have hp := hw (LinearMap.fst ℂ ℂ Bi)
  have hq := Model.fst_param (Model.snd_curve hw)
  have hz := Model.snd_param (Model.snd_curve hw)
  have hl := (hy.mul hp).sub (hx.mul hq)
  have h₁ := (hz.mul ((hx.mul (Scalar.const (A.d^2))).sub
    (hy.mul (Scalar.const (A.c^2))))).sub ((Scalar.const (A.c*A.d)).mul hl)
  have h₂ := (hz.mul (((((Scalar.const 2).mul hy).mul (Scalar.const A.a)).mul (Scalar.const A.c)).sub
    ((((Scalar.const 2).mul hx).mul (Scalar.const A.b)).mul (Scalar.const A.d)))).add
    ((Scalar.const (A.a*A.d+A.b*A.c)).mul hl)
  have h₃ := (hz.mul ((hx.mul (Scalar.const (A.b^2))).sub
    (hy.mul (Scalar.const (A.a^2))))).sub ((Scalar.const (A.a*A.b)).mul hl)
  exact Model.paired (Curve.of_fun h₁) (curve_two h₂ h₃)

lemma test_curve {i j : ℂ → Bi} (hi : Curve i) (hj : Curve j) (x : A.Input) :
    Curve fun s => A.test (i s) (j s) x :=
  A.T_curve (A.quad_curve hi (A.col_curve hj)) (A.con_curve hi) x

lemma quad_lin (w : Tri) (i : Bi) :
    A.quad i w = i.1 • A.quad e₁ w + i.2 • A.quad e₂ w := by
  simp only [quad,iX,iY,e₁,e₂,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul]
  ext <;> ring

def conMid : Tri :=
  (2*A.a*A.B*A.c*A.d + 2*A.b*A.D*A.a*A.b + A.p*(A.a*A.d+A.b*A.c),
   2*A.c*A.B*A.c*A.d + 2*A.d*A.D*A.a*A.b + A.q*(A.a*A.d+A.b*A.c),
   A.a*A.d + A.b*A.c)

lemma con_lin (i : Bi) : A.con i = i.1^2 • A.con e₁ + (i.1*i.2) • A.conMid +
    i.2^2 • A.con e₂ := by
  simp only [con,conMid,iX,iY,Xc,Yc,e₁,e₂,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul]
  ext <;> ring

def slope (i : Bi) (x : A.Input) : Bi :=
  A.T (A.quad e₂ (A.col i)) (A.con e₁) x + A.T (A.quad e₁ (A.col i)) A.conMid x

lemma test_jet (i : Bi) (x : A.Input) :
    Jet (fun t : ℂ => A.test (1,t) i x) (A.test e₁ i x) (A.slope i x) := by
  apply A.T_jet (q := fun t => A.quad (1,t) (A.col i)) (ν := fun t => A.con (1,t))
    (q₁ := A.quad e₂ (A.col i)) (n₁ := A.conMid)
  · apply (Jet.affine (A.quad e₁ (A.col i)) (A.quad e₂ (A.col i))).congr _ rfl rfl
    intro t
    rw [A.quad_lin _ (1,t)]
    simp only [one_smul]
  · apply (Jet.quad (A.con e₁) A.conMid (A.con e₂)).congr _ rfl rfl
    intro t
    rw [A.con_lin (1,t)]
    simp only [one_mul,one_pow,one_smul]

/-- The fixed pair L and the two linear pencils obtained after division. -/
def fixed (i : Bi) := A.T A.binaryQuad (A.con i)

def gamma₁ : Tri :=
  (A.a*A.d^2-A.c*A.c^2,
    2*A.c*A.a*A.c-2*A.a*A.b*A.d,A.a*A.b^2-A.c*A.a^2)

def gamma₂ : Tri :=
  (A.b*A.d^2-A.d*A.c^2,
    2*A.d*A.a*A.c-2*A.b*A.b*A.d,A.b*A.b^2-A.d*A.a^2)

def pencil₁ (i : Bi) :=
  ((-A.B*A.delta*i.1+(A.c*A.p-A.a*A.q)*i.2) • A.binaryQuad + i.2 • A.gamma₁)
def pencil₂ (i : Bi) :=
  ((A.D*A.delta*i.2+(A.d*A.p-A.b*A.q)*i.1) • A.binaryQuad + i.1 • A.gamma₂)

def target₁ (i : Bi) := A.T (A.pencil₁ i) (A.con e₁)
def target₂ (i : Bi) := A.T (A.pencil₂ i) (A.con e₂)

lemma fixed_quad₁ (i : Bi) :
    A.quad i (A.col e₁) = (-A.B*A.delta*i.1) • A.binaryQuad := by
  simp only [quad,col,e₁,iX,iY,binaryQuad,Xw,Yw,delta,Prod.smul_mk,smul_eq_mul]
  ext <;> ring

lemma fixed_quad₂ (i : Bi) :
    A.quad i (A.col e₂) = (A.D*A.delta*i.2) • A.binaryQuad := by
  simp only [quad,col,e₂,iX,iY,binaryQuad,Xw,Yw,delta,Prod.smul_mk,smul_eq_mul]
  ext <;> ring

lemma target_quad₁ (i : Bi) :
    A.quad e₁ (A.col i) = i.1 • A.pencil₁ i := by
  simp only [quad,col,e₁,iX,iY,binaryQuad,Xw,Yw,delta,pencil₁,gamma₁,Prod.smul_mk,
    Prod.mk_add_mk,smul_eq_mul]
  ext <;> ring

lemma target_quad₂ (i : Bi) :
    A.quad e₂ (A.col i) = i.2 • A.pencil₂ i := by
  simp only [quad,col,e₂,iX,iY,binaryQuad,Xw,Yw,delta,pencil₂,gamma₂,Prod.smul_mk,
    Prod.mk_add_mk,smul_eq_mul]
  ext <;> ring

lemma fixed₁ (i : Bi) (x : A.Input) :
    A.test i e₁ x = (-A.B*A.delta*i.1) • A.fixed i x := by
  rw [test,A.fixed_quad₁,T_scale_left,fixed]

lemma fixed₂ (i : Bi) (x : A.Input) :
    A.test i e₂ x = (A.D*A.delta*i.2) • A.fixed i x := by
  rw [test,A.fixed_quad₂,T_scale_left,fixed]

lemma test₁ (i : Bi) (x : A.Input) :
    A.test e₁ i x = i.1 • A.target₁ i x := by
  rw [test,A.target_quad₁,T_scale_left,target₁]

lemma test₂ (i : Bi) (x : A.Input) :
    A.test e₂ i x = i.2 • A.target₂ i x := by
  rw [test,A.target_quad₂,T_scale_left,target₂]

lemma family₁ (hf : A.Fails) {i : Bi} (hi : i.1 ≠ 0) : Dep (A.fixed i) (A.target₁ i) := by
  have h₀ := (hf i e₁).transfer (A.fixed₁ i) (A.test₁ i)
  exact (h₀.scale_left (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr A.B0) A.delta0) hi)).scale_right hi

lemma family₂ (hf : A.Fails) {i : Bi} (hi : i.2 ≠ 0) : Dep (A.fixed i) (A.target₂ i) := by
  have h₀ := (hf i e₂).transfer (A.fixed₂ i) (A.test₂ i)
  exact (h₀.scale_left (mul_ne_zero (mul_ne_zero A.D0 A.delta0) hi)).scale_right hi

lemma con_e₁ : A.con e₁ = (A.Xc A.a A.c,A.Yc A.a A.c,A.a*A.c) := by
  simp [con,e₁,iX,iY]

lemma con_e₂ : A.con e₂ = (A.Xc A.b A.d,A.Yc A.b A.d,A.b*A.d) := by
  simp [con,e₂,iX,iY]

lemma fixed_mode₁ (i : Bi) : A.fixed i A.mode₁ =
    (A.iX i * A.iY i * (-A.a*A.b)) • A.dir₁ := A.mode_T₁ _ _

lemma fixed_mode₂ (i : Bi) : A.fixed i A.mode₂ =
    (-(A.iX i * A.iY i * (-A.c*A.d))) • A.dir₂ := A.mode_T₂ _ _

lemma fixed_src₁ (x : A.Input) :
    A.fixed A.src₁ x = (-(A.B*A.delta^2)) • A.M₁ (A.Xcut x) := by
  rw [fixed,A.con₁,T_scale_right,A.T_h₁]
  module

lemma fixed_src₂ (x : A.Input) :
    A.fixed A.src₂ x = (A.D*A.delta^2) • A.M₂ (A.Ycut x) := by
  rw [fixed,A.con₂,T_scale_right,A.T_h₂]

lemma fixed_con (i : Bi) (x : A.Input) :
    A.fixed i x = -(A.B*A.iY i^2) • A.M₁ (A.Xcut x) +
      (A.D*A.iX i^2) • A.M₂ (A.Ycut x) +
      (A.iX i*A.iY i) • A.T A.binaryQuad (A.p,A.q,1) x := by
  have he : A.con i = (A.B*A.iY i^2) • A.bin₁ + (A.D*A.iX i^2) • A.bin₂ +
      (A.iX i*A.iY i) • ((A.p,A.q,1) : Tri) := by
    simp only [con,Xc,Yc,bin₁,bin₂,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul]
    ext <;> ring
  rw [fixed,he,T_add_right,T_add_right,T_scale_right,T_scale_right,T_scale_right,
    A.T_h₁,A.T_h₂]
  module


lemma target₁_linear (i : Bi) (x : A.Input) :
    A.target₁ i x = i.1 • A.target₁ e₁ x + i.2 • A.target₁ e₂ x := by
  have he : A.pencil₁ i = i.1 • A.pencil₁ e₁ + i.2 • A.pencil₁ e₂ := by
    simp only [pencil₁,e₁,e₂]
    module
  rw [target₁,he,T_add_left,T_scale_left,T_scale_left]
  rfl

lemma target₂_linear (i : Bi) (x : A.Input) :
    A.target₂ i x = i.1 • A.target₂ e₁ x + i.2 • A.target₂ e₂ x := by
  have he : A.pencil₂ i = i.1 • A.pencil₂ e₁ + i.2 • A.pencil₂ e₂ := by
    simp only [pencil₂,e₁,e₂]
    module
  rw [target₂,he,T_add_left,T_scale_left,T_scale_left]
  rfl

lemma target₁_self (x : A.Input) : A.target₁ e₁ x = (-A.B*A.delta) • A.fixed e₁ x := by
  have he := A.test₁ e₁ x
  rw [A.fixed₁] at he
  simpa only [e₁,one_smul,mul_one] using he.symm

lemma target₂_self (x : A.Input) : A.target₂ e₂ x = (A.D*A.delta) • A.fixed e₂ x := by
  have he := A.test₂ e₂ x
  rw [A.fixed₂] at he
  simpa only [e₂,one_smul,mul_one] using he.symm

lemma target₁_curve {i : ℂ → Bi} (hi : Curve i) (x : A.Input) :
    Curve fun t => A.target₁ (i t) x := by
  conv => arg 1; ext t; rw [A.target₁_linear (i t)]
  exact (Curve.smul (Model.fst_param hi) (Curve.const _)).add
    (Curve.smul (Model.snd_param hi) (Curve.const _))

lemma target₂_curve {i : ℂ → Bi} (hi : Curve i) (x : A.Input) :
    Curve fun t => A.target₂ (i t) x := by
  conv => arg 1; ext t; rw [A.target₂_linear (i t)]
  exact (Curve.smul (Model.fst_param hi) (Curve.const _)).add
    (Curve.smul (Model.snd_param hi) (Curve.const _))

lemma fixed_curve {i : ℂ → Bi} (hi : Curve i) (x : A.Input) :
    Curve fun t => A.fixed (i t) x :=
  A.T_curve (Curve.const _) (A.con_curve hi) x

lemma fixed_product (i : Bi) (r s : ℂ) (w : Bi)
    (h₁ : A.Xc r s * w.1 = r*s*w.2) (h₂ : A.Yc r s * w.2 = r*s*w.1)
    (h₀ : (A.d*r-A.b*s)*(A.a*s-A.c*r) = 0) :
    A.fixed i (A.product r s w h₁ h₂) = 0 := by
  rw [fixed,A.product_T]
  have he : A.binaryQuad.1*r^2 + A.binaryQuad.2.1*r*s + A.binaryQuad.2.2*s^2 = 0 := by
    dsimp only [binaryQuad]
    linear_combination h₀
  rw [he,zero_smul]

lemma fixed_independent (hb : A.b ≠ 0) (hc : A.c ≠ 0) {i : Bi}
    (hi : A.iX i*A.iY i ≠ 0) :
    wedge (A.fixed i A.mode₁) (A.fixed i A.mode₂) ≠ 0 := by
  rw [A.fixed_mode₁,A.fixed_mode₂,wedge_smul_left,wedge_smul_right]
  exact mul_ne_zero (mul_ne_zero hi (mul_ne_zero (neg_ne_zero.mpr A.a0) hb))
    (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hi (mul_ne_zero (neg_ne_zero.mpr hc) A.d0)))
      A.independent)

lemma fixed_full (hb : A.b ≠ 0) (hc : A.c ≠ 0) {i : Bi}
    (hi : A.iX i*A.iY i ≠ 0) (p : Bi) (hz : ∀ x, dot p (A.fixed i x) = 0) : p = 0 :=
  annihilate (A.fixed_independent hb hc hi) (hz _) (hz _)

def evaluate (q : Tri) (x y : ℂ) := q.1*x^2+q.2.1*x*y+q.2.2*y^2

lemma evaluation (i : Bi) (w : Tri) (x y : ℂ) :
    evaluate (A.quad i w) x y =
      w.2.2*(A.iX i*(A.d*x-A.b*y)^2 - A.iY i*(A.a*y-A.c*x)^2) +
      (A.iY i*w.1 - A.iX i*w.2.1)*(A.d*x-A.b*y)*(A.a*y-A.c*x) := by
  dsimp only [evaluate,quad]
  ring

lemma eval₁ (i : Bi) (w : Tri) :
    evaluate (A.quad i w) A.a A.c = w.2.2*A.iX i*A.delta^2 := by
  rw [A.evaluation]
  unfold delta
  ring

lemma eval₂ (i : Bi) (w : Tri) :
    evaluate (A.quad i w) A.b A.d = -(w.2.2*A.iY i*A.delta^2) := by
  rw [A.evaluation]
  unfold delta
  ring

lemma pencil₁_left (i : Bi) :
    evaluate (A.pencil₁ i) A.a A.c = i.2*A.a*A.delta^2 := by
  simp only [evaluate,pencil₁,binaryQuad,gamma₁,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,delta]
  ring

lemma pencil₁_right (i : Bi) :
    evaluate (A.pencil₁ i) A.b A.d = -(i.2*A.c*A.delta^2) := by
  simp only [evaluate,pencil₁,binaryQuad,gamma₁,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,delta]
  ring

lemma pencil₂_left (i : Bi) :
    evaluate (A.pencil₂ i) A.a A.c = i.1*A.b*A.delta^2 := by
  simp only [evaluate,pencil₂,binaryQuad,gamma₂,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,delta]
  ring

lemma pencil₂_right (i : Bi) :
    evaluate (A.pencil₂ i) A.b A.d = -(i.1*A.d*A.delta^2) := by
  simp only [evaluate,pencil₂,binaryQuad,gamma₂,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,delta]
  ring

end Split

end
end PU2.QR3.G10NoPlane
