module

public import PU2.QutritRank3G10NoPlaneModelsSix

@[expose] public section


/-!
# Independent-parameter rows in binary coordinates

We express the two rows on a fixed six-space. The three inputs r,t,u
of the quadratic correspond to X², XY and Y². The coefficient formulas
are polynomial even when the middle column lies on the binary plane.
An overall nonzero determinant comes from changing the first basis.
-/

namespace PU2.QR3.G10NoPlane
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z : V}

namespace Split
variable (A : Split h z)

/-- Quadratic coefficients and physical evaluations are homogeneous triples. -/
abbrev Tri := ℂ × ℂ × ℂ

def con (i : Bi) : Tri :=
  (A.Xc (A.iX i) (A.iY i), A.Yc (A.iX i) (A.iY i), A.iX i * A.iY i)

def col (i : Bi) : Tri := (A.Xw i,A.Yw i,i.1*i.2)

def quad (i : Bi) (w : Tri) : Tri :=
  let x := A.iX i
  let y := A.iY i
  let l := y*w.1-x*w.2.1
  (w.2.2*(x*A.d^2-y*A.c^2)-A.c*A.d*l,
    w.2.2*(2*y*A.a*A.c-2*x*A.b*A.d)+(A.a*A.d+A.b*A.c)*l,
    w.2.2*(x*A.b^2-y*A.a^2)-A.a*A.b*l)

def H₁ (q : Tri) (Z : GS h 3) : GS h 1 :=
  q.2.2 • A.P Z + A.B • (q.1 • A.U Z + q.2.1 • A.Vv Z)

def H₂ (q : Tri) (Z : GS h 3) : GS h 1 :=
  -(q.1 • A.Q Z) - A.D • (q.2.1 • A.U Z + q.2.2 • A.Vv Z)

lemma x_left {Z : GS h 3} (hz : cut h 2 z Z = 0) :
    A.delta • cut h 2 A.e.x Z = A.d • cut h 2 A.f.x Z - A.b • cut h 2 A.f.y Z := by
  rw [A.formX,A.formY,cut_add,cut_add,cut_add,cut_add]
  simp only [QSkew.cut_smul,hz,smul_zero,add_zero,delta]
  module

lemma y_left {Z : GS h 3} (hz : cut h 2 z Z = 0) :
    A.delta • cut h 2 A.e.y Z = A.a • cut h 2 A.f.y Z - A.c • cut h 2 A.f.x Z := by
  rw [A.formX,A.formY,cut_add,cut_add,cut_add,cut_add]
  simp only [QSkew.cut_smul,hz,smul_zero,add_zero,delta]
  module

/-- A point of the binary line acts diagonally on binary letters. -/
lemma spread {n : ℕ} (T U : GS h (n+1)) :
    A.model.send n (T,U) =
      (cut h n A.e.x (A.a • T + A.b • U) - A.B • cut h n z (A.c • T + A.d • U),
       cut h n A.e.y (A.c • T + A.d • U) - A.D • cut h n z (A.a • T + A.b • U)) := by
  rw [Model.send_apply]
  apply Prod.ext <;>
    simp only [Prod.fst_add,Prod.snd_add,Model.act_fst,Model.act_snd,model,map_neg,
      map_add,map_smul,A.e.bz,A.e.az,smul_eq_mul,a,b,c,d] <;> module


def stage (i j : Bi) (Z : GS h 3) :=
  A.model.adj (A.model.bin i) (A.model.act 2 (A.aux j) Z)

lemma stage_eval {Z : GS h 3} (hz : cut h 2 z Z = 0) (i j : Bi) :
    A.stage i j Z =
     (A.iY i • (A.Xw j • cut h 2 A.e.x Z - (j.1*j.2) • cut h 2 A.e.y Z),
      A.iX i • (A.Yw j • cut h 2 A.e.y Z - (j.1*j.2) • cut h 2 A.e.x Z)) := by
  rw [stage,Model.adj_apply,Model.act_fst,Model.act_snd]
  have ht : ev (A.aux j) z = j.1*j.2 := (ev_comm _ _).trans (A.e.point_z _ _ _)
  have hx : A.model.a = A.f.x := rfl
  have hy : A.model.c = A.f.y := rfl
  have hb : A.model.b = -z := rfl
  have he : A.model.e = A.e := rfl
  simp only [hx,hy,hb,he,map_neg,A.model.bin_z,A.X_bin,A.Y_bin,A.X_aux,A.Y_aux,ht,
    hz,smul_zero,add_zero,neg_zero,zero_smul,sub_zero]
  apply Prod.ext <;> dsimp only <;> module

def coeffX (i j : Bi) (a b : ℂ) :=
  a * A.iY i * (A.d*A.Xw j + A.c*(j.1*j.2)) -
  b * A.iX i * (A.d*(j.1*j.2) + A.c*A.Yw j)

def coeffY (i j : Bi) (a b : ℂ) :=
  -a * A.iY i * (A.b*A.Xw j + A.a*(j.1*j.2)) +
   b * A.iX i * (A.b*(j.1*j.2) + A.a*A.Yw j)

lemma stage_coeff {Z : GS h 3} (hz : cut h 2 z Z = 0) (i j : Bi) (a b : ℂ) :
    A.delta • (a • (A.stage i j Z).1 + b • (A.stage i j Z).2) =
      A.coeffX i j a b • cut h 2 A.f.x Z + A.coeffY i j a b • cut h 2 A.f.y Z := by
  rw [A.stage_eval hz]
  dsimp only [coeffX,coeffY]
  linear_combination (norm := module)
    (a*A.iY i*A.Xw j - b*A.iX i*(j.1*j.2)) • A.x_left hz +
    (b*A.iX i*A.Yw j - a*A.iY i*(j.1*j.2)) • A.y_left hz

lemma quad_eq (i j : Bi) :
    A.quad i (A.col j) =
      (-A.coeffX i j A.c A.d,A.coeffX i j A.a A.b - A.coeffY i j A.c A.d,
       A.coeffY i j A.a A.b) := by
  simp only [quad,col,coeffX,coeffY]
  ext <;> ring

lemma stage_out {Z : GS h 3} (hz : cut h 2 z Z = 0) (i j : Bi) :
    A.delta • A.model.send 1 (A.stage i j Z) =
      (A.H₁ (A.quad i (A.col j)) Z,A.H₂ (A.quad i (A.col j)) Z) := by
  have hs := A.spread (A.stage i j Z).1 (A.stage i j Z).2
  rw [Prod.mk.eta] at hs
  rw [hs,A.quad_eq]
  have h₁ := A.stage_coeff hz i j A.a A.b
  have h₂ := A.stage_coeff hz i j A.c A.d
  have hx := congrArg (cut h 1 A.e.x) h₁
  have hy := congrArg (cut h 1 A.e.y) h₂
  have hu := congrArg (cut h 1 z) h₁
  have hv := congrArg (cut h 1 z) h₂
  simp only [map_add,map_smul,A.diagX hz,A.diagY hz] at hx hy hu hv
  apply Prod.ext
  · dsimp only [Prod.smul_fst,H₁]
    simp only [map_add,map_smul]
    dsimp only [P,U,Vv,after,LinearMap.comp_apply] at hx hv ⊢
    linear_combination (norm := module) hx - A.B • hv
  · dsimp only [Prod.smul_snd,H₂]
    simp only [map_add,map_smul]
    dsimp only [Q,U,Vv,after,LinearMap.comp_apply] at hy hu ⊢
    linear_combination (norm := module) hy - A.D • hu

/-- The three components are Xν, Yν and zν. -/
def T (q ν : Tri) (i : A.Input) : Bi :=
  let r := q.1
  let t := q.2.1
  let u := q.2.2
  ν.2.1 • (u • A.L i.u i.v + A.B • (r • A.E i.u + t • A.E i.v)) -
  ν.1 • (r • A.R i.u i.v + A.D • (t • A.F i.u + u • A.F i.v)) +
  ν.2.2 • (u • i.m - r • i.n +
    A.B • (r • A.F i.u + t • A.F i.v) - A.D • (t • A.E i.u + u • A.E i.v))

def test (i j : Bi) := A.T (A.quad i (A.col j)) (A.con i)

lemma last_out (r s : ℂ) (U V : GS h 1) :
    ((scalar h).prodMap (scalar h))
      (A.model.send 0 (A.model.adj (A.succAt r s) (U,V))) =
      A.Yc r s • A.out A.e.b U + A.Xc r s • A.out A.e.a V +
        (r*s) • (A.out A.e.b V + A.out A.e.a U) := by
  have hf (x y : GS h 1) :
      ((scalar h).prodMap (scalar h)) (A.model.send 0 (x,y)) =
      A.out A.e.b x + A.out A.e.a y := by
    rw [Model.send_apply,map_add]
    rfl
  have hb : A.model.b = -z := rfl
  have hz : ev (A.succAt r s) z = r*s := (ev_comm _ _).trans (A.e.point_z _ _ _)
  rw [Model.adj_apply,hf,hb,map_neg,hz,show A.model.a = A.f.x by rfl,
    show A.model.c = A.f.y by rfl,A.X_succAt,A.Y_succAt]
  simp only [map_sub,map_smul]
  module

lemma last_stage (i : Bi) (q : Tri) (Z : QBoundary.D h 3 z) :
    (scalar h).prodMap (scalar h)
      (A.model.send 0 (A.model.adj (A.model.next (A.model.bin i))
        (A.H₁ q Z.val,A.H₂ q Z.val))) =
    A.T q (A.con i) (A.data Z) := by
  have hz : cut h 2 z Z.val = 0 := LinearMap.mem_ker.mp Z.property
  rw [A.next_bin,A.last_out]
  simp only [H₁,H₂,map_smul,map_add,map_sub,map_neg,A.left_P hz,A.right_Q hz,A.out_E (A.U_z _),
    A.out_E (A.V_z _),A.out_F (A.U_z _),A.out_F (A.V_z _),T,con,data,Uv,Vb]
  module

lemma test_eq (i j : Bi) (Z : QBoundary.D h 3 z) :
    A.delta • A.model.test (A.model.bin i) (A.aux j) Z.val = A.test i j (A.data Z) := by
  have hz : cut h 2 z Z.val = 0 := LinearMap.mem_ker.mp Z.property
  have he := A.stage_out hz i j
  unfold stage at he
  rw [Model.test_apply,← map_smul,← map_smul,← map_smul,he,A.last_stage]
  rfl

def Fails : Prop := ∀ i j, Dep (A.test i j) (A.test j i)

lemma failure (hn : ¬ dim h 5 ≤ 2) : A.Fails := by
  intro i j
  obtain ⟨p,q,hpq,he⟩ := A.columns.failure hn i j
  refine ⟨p,q,hpq,fun v => ?_⟩
  obtain ⟨Z,rfl⟩ := A.realize v
  rw [← A.test_eq,← A.test_eq,dot_smul,dot_smul,← mul_add]
  have hh := he Z
  rw [show A.columns.w i = A.aux i by rfl,show A.columns.w j = A.aux j by rfl] at hh
  rw [hh,mul_zero]


def binaryQuad : Tri := (-A.c*A.d,A.a*A.d + A.b*A.c,-A.a*A.b)

def Xcut (i : A.Input) := A.d • i.u - A.b • i.v
def Ycut (i : A.Input) := A.a • i.v - A.c • i.u

/-- The two site maps evaluated at the continuations of the two targets. -/
def mat (r s : ℂ) (w : Bi) : Bi :=
  (A.Xc r s*w.1-r*s*w.2, A.Yc r s*w.2-r*s*w.1)

def M₁ := A.mat A.a A.c
def M₂ := A.mat A.b A.d

def disc (r s : ℂ) := A.Xc r s*A.Yc r s - (r*s)^2

lemma mat_inj {r s : ℂ} (hd : A.disc r s ≠ 0) {w : Bi} (hh : A.mat r s w = 0) : w = 0 := by
  have h₁ := congrArg Prod.fst hh
  have h₂ := congrArg Prod.snd hh
  simp only [mat,Prod.fst_zero,Prod.snd_zero] at h₁ h₂
  apply Prod.ext
  · apply (mul_eq_zero.mp (show A.disc r s * w.1 = 0 from ?_)).resolve_left hd
    unfold disc
    linear_combination A.Yc r s * h₁ + r*s * h₂
  · apply (mul_eq_zero.mp (show A.disc r s * w.2 = 0 from ?_)).resolve_left hd
    unfold disc
    linear_combination A.Xc r s * h₂ + r*s * h₁

lemma mat_surj {r s : ℂ} (hd : A.disc r s ≠ 0) : Function.Surjective (A.mat r s) := by
  intro w
  refine ⟨((A.Yc r s*w.1 + r*s*w.2)/A.disc r s,(A.Xc r s*w.2+r*s*w.1)/A.disc r s),?_⟩
  apply Prod.ext <;> dsimp only [mat] <;> field_simp <;> unfold disc <;> ring

lemma mat_smul (r s : ℂ) (w : Bi) (l : ℂ) : A.mat r s (l • w) = l • A.mat r s w := by
  apply Prod.ext <;> simp only [mat,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

lemma mode_T₁ (q ν : Tri) :
    A.T q ν A.mode₁ = (ν.2.2*q.2.2) • A.dir₁ := by
  simp [T,mode₁,L,R,E,F,G,smul_smul]

lemma mode_T₂ (q ν : Tri) :
    A.T q ν A.mode₂ = (-(ν.2.2*q.1)) • A.dir₂ := by
  simp [T,mode₂,L,R,E,F,G,smul_smul]

/-- Substitute one of the pure triples into the secant matrix.
In the last factor the two equations are diagonal. -/
lemma product_T (q ν : Tri) (r s : ℂ) (w : Bi)
    (h₁ : A.Xc r s * w.1 = r*s*w.2) (h₂ : A.Yc r s * w.2 = r*s*w.1) :
    A.T q ν (A.product r s w h₁ h₂) =
      (q.1*r^2+q.2.1*r*s+q.2.2*s^2) •
        ((A.B*s*ν.2.1-A.D*r*ν.2.2) • A.E w +
         (A.B*s*ν.2.2-A.D*r*ν.1) • A.F w) := by
  have hL : A.L ((r^2*s) • w) ((r*s^2) • w) = (A.B*s^3) • A.E w := by
    unfold Xc at h₁
    unfold Yc at h₂
    apply Prod.ext <;> simp only [L,E,F,G,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,
      Prod.snd_sub,Prod.fst_neg,Prod.snd_neg,smul_eq_mul]
    · linear_combination -s*h₁
    · linear_combination -s*h₂
  have hR : A.R ((r^2*s) • w) ((r*s^2) • w) = (A.D*r^3) • A.F w := by
    unfold Xc at h₁
    unfold Yc at h₂
    apply Prod.ext <;> simp only [R,E,F,G,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,
      Prod.snd_sub,Prod.fst_neg,Prod.snd_neg,smul_eq_mul]
    · linear_combination -r*h₁
    · linear_combination -r*h₂
  simp only [T,product,hL,hR]
  apply Prod.ext <;> simp only [E,F,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,
    Prod.snd_add,Prod.fst_sub,Prod.snd_sub,smul_eq_mul] <;> ring


lemma T_add_left (q q' ν : Tri) (v : A.Input) :
    A.T (q+q') ν v = A.T q ν v + A.T q' ν v := by
  simp only [T,Prod.fst_add,Prod.snd_add]
  module

lemma T_add_right (q ν ν' : Tri) (v : A.Input) :
    A.T q (ν+ν') v = A.T q ν v + A.T q ν' v := by
  simp only [T,Prod.fst_add,Prod.snd_add]
  module

lemma T_scale_left (q ν : Tri) (s : ℂ) (v : A.Input) :
    A.T (s • q) ν v = s • A.T q ν v := by
  simp only [T,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  module

lemma T_scale_right (q ν : Tri) (s : ℂ) (v : A.Input) :
    A.T q (s • ν) v = s • A.T q ν v := by
  simp only [T,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  module

def bin₁ : Tri := (A.a,A.c,0)
def bin₂ : Tri := (A.b,A.d,0)
def lift₁ : Tri := (-A.c^2,2*A.a*A.c,-A.a^2)
def lift₂ : Tri := (A.d^2,-2*A.b*A.d,A.b^2)

lemma T_h₁ (v : A.Input) :
    A.T A.binaryQuad A.bin₁ v = -A.M₁ (A.Xcut v) := by
  simp only [T,binaryQuad,bin₁,zero_smul,add_zero]
  apply Prod.ext <;>
    simp only [M₁,mat,Xc,Yc,Xcut,L,R,E,F,G,Prod.fst_add,Prod.snd_add,
      Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] <;> ring

lemma T_h₂ (v : A.Input) :
    A.T A.binaryQuad A.bin₂ v = A.M₂ (A.Ycut v) := by
  simp only [T,binaryQuad,bin₂,zero_smul,add_zero]
  apply Prod.ext <;>
    simp only [M₂,mat,Xc,Yc,Ycut,L,R,E,F,G,Prod.fst_add,Prod.snd_add,
      Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] <;> ring

lemma T_lift₁ (v : A.Input) :
    A.T A.lift₁ A.bin₁ v = A.M₁ (A.Ycut v) := by
  simp only [T,lift₁,bin₁,zero_smul,add_zero]
  apply Prod.ext <;>
    simp only [M₁,mat,Xc,Yc,Ycut,L,R,E,F,G,Prod.fst_add,Prod.snd_add,
      Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] <;> ring

lemma T_lift₂ (v : A.Input) :
    A.T A.lift₂ A.bin₂ v = A.M₂ (A.Xcut v) := by
  simp only [T,lift₂,bin₂,zero_smul,add_zero]
  apply Prod.ext <;>
    simp only [M₂,mat,Xc,Yc,Xcut,L,R,E,F,G,Prod.fst_add,Prod.snd_add,
      Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] <;> ring

lemma con₁ : A.con A.src₁ = (A.B*A.delta^2) • A.bin₁ := by
  simp only [con,A.X₁,A.Y₁,Xc,Yc,bin₁,Prod.smul_mk,smul_eq_mul]
  ext <;> ring

lemma con₂ : A.con A.src₂ = (A.D*A.delta^2) • A.bin₂ := by
  simp only [con,A.X₂,A.Y₂,Xc,Yc,bin₂,Prod.smul_mk,smul_eq_mul]
  ext <;> ring

lemma quad₁ (w : Tri) :
    A.quad A.src₁ w = A.delta • (w.1 • A.binaryQuad + w.2.2 • A.lift₁) := by
  simp only [quad,A.X₁,A.Y₁,binaryQuad,lift₁,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul]
  ext <;> ring

lemma quad₂ (w : Tri) :
    A.quad A.src₂ w = A.delta • ((-w.2.1) • A.binaryQuad + w.2.2 • A.lift₂) := by
  simp only [quad,A.X₂,A.Y₂,binaryQuad,lift₂,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul]
  ext <;> ring

/-- Formula (40) at the two endpoints. -/
lemma at₁ (j : Bi) (v : A.Input) :
    A.test A.src₁ j v = (A.B*A.delta^3) •
      ((-(A.Xw j)) • A.M₁ (A.Xcut v) + (j.1*j.2) • A.M₁ (A.Ycut v)) := by
  rw [test,A.con₁,A.quad₁,T_scale_right,T_scale_left,T_add_left,T_scale_left,T_scale_left,
    T_h₁,T_lift₁]
  dsimp only [col]
  module

lemma at₂ (j : Bi) (v : A.Input) :
    A.test A.src₂ j v = (A.D*A.delta^3) •
      ((-(A.Yw j)) • A.M₂ (A.Ycut v) + (j.1*j.2) • A.M₂ (A.Xcut v)) := by
  rw [test,A.con₂,A.quad₂,T_scale_right,T_scale_left,T_add_left,T_scale_left,T_scale_left,
    T_h₂,T_lift₂]
  dsimp only [col]
  module

end Split

end
end PU2.QR3.G10NoPlane
