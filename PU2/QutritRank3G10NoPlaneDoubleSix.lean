module

public import PU2.QutritRank3G10NoPlaneDoubleModel
public import PU2.QutritRank3G10NoPlaneModelsSix

@[expose] public section


/-!
# The value and derivative coordinates at a double edge

The unrestricted off-plane components are xz and yz. In the kernel
of that projection the two coordinates are the last z coefficients
of xy and yy. They retain both the binary triple and its derivative.
We solve the bonds with no assumptions on the continuation of b.
-/

namespace PU2.QR3.G10NoPlane
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z : V}

namespace DoubleChart
variable (A : DoubleChart h z)

abbrev Letter := ℂ × ℂ × ℂ

def extB (u : Bi) : Letter := (u.1,u.2,0)
def read : GS h 1 →ₗ[ℂ] Letter :=
  ((scalar h).comp (cut h 0 A.e.x)).prod
    (((scalar h).comp (cut h 0 A.e.y)).prod ((scalar h).comp (cut h 0 z)))

lemma read_apply (T : GS h 1) : A.read T =
    (scalar h (cut h 0 A.e.x T),scalar h (cut h 0 A.e.y T),scalar h (cut h 0 z T)) := by
  rw [read,LinearMap.prod_apply]
  rfl

lemma read_eq_zero {T : GS h 1} (ht : A.read T = 0) : T = 0 := by
  rw [A.read_apply] at ht
  refine cut_frame A.e.forms ?_ ?_ ?_
  · apply scalar_injective h
    rw [map_zero]
    exact congrArg Prod.fst ht
  · apply scalar_injective h
    rw [map_zero]
    exact congrArg Prod.fst (congrArg Prod.snd ht)
  · apply scalar_injective h
    rw [map_zero]
    exact congrArg Prod.snd (congrArg Prod.snd ht)

lemma read_bin {T : GS h 1} (ht : cut h 0 z T = 0) :
    A.read T = extB (readOne A.e h T) := by
  rw [A.read_apply,ht,map_zero]
  rfl

def U := after h A.e.x z
def Vv := after h A.e.y z
def P := after h A.e.x A.e.y
def Q := after h A.e.y A.e.y
def K := after h A.e.y A.e.x
def J := after h A.e.x A.e.x

def input : D h 3 z →ₗ[ℂ] Six :=
  (((readOne A.e h).comp A.U).prod (((readOne A.e h).comp A.Vv).prod
    (((scalar h).comp ((cut h 0 z).comp A.P)).prod
     ((scalar h).comp ((cut h 0 z).comp A.Q))))).comp (D h 3 z).subtype

lemma input_apply (Z : D h 3 z) : A.input Z =
    (readOne A.e h (A.U Z.val), readOne A.e h (A.Vv Z.val),
      scalar h (cut h 0 z (A.P Z.val)),scalar h (cut h 0 z (A.Q Z.val))) := by
  simp only [input,LinearMap.prod_apply,LinearMap.comp_apply,Submodule.subtype_apply,Function.prod]

lemma U_z (Z : GS h 3) : cut h 0 z (A.U Z) = 0 :=
  A.model.square_cut (cut h 2 A.e.x Z)
lemma V_z (Z : GS h 3) : cut h 0 z (A.Vv Z) = 0 :=
  A.model.square_cut (cut h 2 A.e.y Z)

lemma first {Z : GS h 3} (hz : cut h 2 z Z = 0) :
    A.r • A.J Z + A.k • A.K Z + A.Q Z + A.p • A.U Z + A.q • A.Vv Z = 0 ∧
    A.K Z + A.U Z + A.t • A.Vv Z = 0 := by
  have h₁ := row_cut A.tab.fst Z
  have h₂ := row_cut A.tab.snd Z
  simp only [cut_add,QSkew.cut_smul,map_add,map_smul,hz,map_zero] at h₁ h₂
  simp only [J,K,Q,U,Vv,after,LinearMap.comp_apply]
  constructor
  · linear_combination (norm := module) h₁
  · linear_combination (norm := module) h₂

lemma last (T : GS h 2) :
    let x := A.read (cut h 1 A.e.x T)
    let y := A.read (cut h 1 A.e.y T)
    let s := A.read (cut h 1 z T)
    A.r*x.1 + A.k*y.1 + y.2.1 + A.p*x.2.2 + A.q*y.2.2 = 0 ∧
    y.1 + s.2.1 + x.2.2 + A.t*y.2.2 = 0 := by
  have h₁ := congrArg (scalar h) (row_cut A.tab.fst T)
  have h₂ := congrArg (scalar h) (row_cut A.tab.snd T)
  simp only [cut_add,QSkew.cut_smul,map_add,map_smul,map_zero,smul_eq_mul] at h₁ h₂
  simp only [A.read_apply]
  constructor
  · linear_combination h₁
  · linear_combination h₂

def qx (x : Six) := -x.2.1.2 - A.t*x.2.2.2
def qy (x : Six) := A.r*(x.1.1+A.t*x.2.1.1) - A.k*A.qx x - A.q*x.2.2.2
def px (x : Six) := -x.1.2 + x.2.2.2/A.r - A.t*x.2.2.1
def py (x : Six) := (A.p-A.k)*x.1.1 + A.d*x.2.1.1 + A.qx x - A.k*A.px x +
    A.p*(x.2.2.2/A.r) - A.q*x.2.2.1

def letterQ (x : Six) : Letter := (A.qx x,A.qy x,x.2.2.2)
def letterP (x : Six) : Letter := (A.px x,A.py x,x.2.2.1)
def letterK (x : Six) : Letter := -extB x.1 - A.t • extB x.2.1
def letterJ (x : Six) : Letter :=
  A.r⁻¹ • ((A.k-A.p) • extB x.1 - A.d • extB x.2.1 - A.letterQ x)


variable (Z : D h 3 z)

lemma read_U : A.read (A.U Z.val) = extB (A.input Z).1 := by
  rw [A.read_bin (A.U_z _),A.input_apply]

lemma read_V : A.read (A.Vv Z.val) = extB (A.input Z).2.1 := by
  rw [A.read_bin (A.V_z _),A.input_apply]

lemma read_K : A.read (A.K Z.val) = A.letterK (A.input Z) := by
  have hz : cut h 2 z Z.val = 0 := LinearMap.mem_ker.mp Z.property
  have hh := congrArg A.read (A.first hz).2
  rw [map_add,map_add,map_smul,map_zero,A.read_U Z,A.read_V Z] at hh
  unfold letterK
  linear_combination (norm := module) hh

lemma read_Q : A.read (A.Q Z.val) = A.letterQ (A.input Z) := by
  obtain ⟨h₁,h₂⟩ := A.last (cut h 2 A.e.y Z.val)
  change A.r*(A.read (A.K Z.val)).1 + A.k*(A.read (A.Q Z.val)).1 +
    (A.read (A.Q Z.val)).2.1 + A.p*(A.read (A.K Z.val)).2.2 +
    A.q*(A.read (A.Q Z.val)).2.2 = 0 at h₁
  change (A.read (A.Q Z.val)).1 + (A.read (A.Vv Z.val)).2.1 +
    (A.read (A.K Z.val)).2.2 + A.t*(A.read (A.Q Z.val)).2.2 = 0 at h₂
  have hq : (A.read (A.Q Z.val)).2.2 = (A.input Z).2.2.2 := by
    rw [A.read_apply,A.input_apply]
  rw [A.read_K Z,hq] at h₁
  rw [A.read_K Z,A.read_V Z,hq] at h₂
  simp only [letterK,extB,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_neg,Prod.snd_neg,smul_eq_mul] at h₁ h₂
  have hx : (A.read (A.Q Z.val)).1 = A.qx (A.input Z) := by
    unfold qx
    linear_combination h₂
  rw [hx] at h₁
  refine Prod.ext hx (Prod.ext ?_ hq)
  dsimp only [letterQ,qy]
  linear_combination h₁

lemma read_J : A.read (A.J Z.val) = A.letterJ (A.input Z) := by
  have hz : cut h 2 z Z.val = 0 := LinearMap.mem_ker.mp Z.property
  have hh := congrArg A.read (A.first hz).1
  simp only [map_add,map_smul,map_zero,A.read_U Z,A.read_V Z,A.read_K Z,A.read_Q Z] at hh
  unfold letterJ
  apply smul_right_injective _ A.rn
  dsimp only
  rw [smul_inv_smul₀ A.rn]
  unfold letterK at hh
  unfold d
  linear_combination (norm := module) hh

lemma Jx (u : Six) : A.r*(A.letterJ u).1 =
    (A.k-A.p)*u.1.1-A.d*u.2.1.1 - A.qx u := by
  simp only [letterJ,letterQ,extB,Prod.smul_fst,Prod.fst_sub,smul_eq_mul]
  rw [← mul_assoc,mul_inv_cancel₀ A.rn,one_mul]

lemma Jz (u : Six) : (A.letterJ u).2.2 = -(u.2.2.2/A.r) := by
  simp only [letterJ,letterQ,extB,Prod.smul_snd,Prod.snd_sub,smul_eq_mul]
  ring

lemma read_P : A.read (A.P Z.val) = A.letterP (A.input Z) := by
  obtain ⟨h₁,h₂⟩ := A.last (cut h 2 A.e.x Z.val)
  change A.r*(A.read (A.J Z.val)).1 + A.k*(A.read (A.P Z.val)).1 +
    (A.read (A.P Z.val)).2.1 + A.p*(A.read (A.J Z.val)).2.2 +
    A.q*(A.read (A.P Z.val)).2.2 = 0 at h₁
  change (A.read (A.P Z.val)).1 + (A.read (A.U Z.val)).2.1 +
    (A.read (A.J Z.val)).2.2 + A.t*(A.read (A.P Z.val)).2.2 = 0 at h₂
  have hp : (A.read (A.P Z.val)).2.2 = (A.input Z).2.2.1 := by
    rw [A.read_apply,A.input_apply]
  rw [A.read_J Z,A.Jx,A.Jz,hp] at h₁
  rw [A.read_J Z,A.read_U Z,A.Jz,hp] at h₂
  have hx : (A.read (A.P Z.val)).1 = A.px (A.input Z) := by
    dsimp only [extB] at h₂
    unfold px
    linear_combination h₂
  rw [hx] at h₁
  refine Prod.ext hx (Prod.ext ?_ hp)
  dsimp only [letterP,py]
  linear_combination h₁

lemma input_inj : Function.Injective A.input := by
  rw [injective_iff_map_eq_zero]
  intro Z he
  have hu := A.read_U Z
  have hv := A.read_V Z
  have hm := A.read_P Z
  have hn := A.read_Q Z
  have hk := A.read_K Z
  have hj := A.read_J Z
  simp [he,letterP,letterQ,letterK,letterJ,px,py,qx,qy,extB] at hu hv hm hn hk hj
  have hz : cut h 2 z Z.val = 0 := LinearMap.mem_ker.mp Z.property
  apply Subtype.ext
  apply cut_frame A.e.forms _ _ hz
  · exact pair_zero A.e (A.read_eq_zero hj) (A.read_eq_zero hm) (A.read_eq_zero hu)
  · exact pair_zero A.e (A.read_eq_zero hk) (A.read_eq_zero hn) (A.read_eq_zero hv)

lemma input_surj : Function.Surjective A.input :=
  Split.onto_six (E := GS h 3) (D h 3 z) A.input A.input_inj A.tab.sq.D3

/-- The two functionals taking a last letter to the two nonsquare
outputs for each of the two binary first letters. -/
def firstOut : Letter →ₗ[ℂ] Bi :=
  (A.r • LinearMap.fst ℂ ℂ Bi + A.p •
    ((LinearMap.snd ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ Bi))).prod
    ((LinearMap.snd ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ Bi))

def lastOut : Letter →ₗ[ℂ] Bi :=
  (A.k • LinearMap.fst ℂ ℂ Bi +
    (LinearMap.fst ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ Bi) +
    A.q • ((LinearMap.snd ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ Bi))).prod
    (LinearMap.fst ℂ ℂ Bi + A.t • ((LinearMap.snd ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ Bi)))

lemma firstOut_apply (l : Letter) : A.firstOut l = (A.r*l.1+A.p*l.2.2,l.2.2) := rfl
lemma lastOut_apply (l : Letter) : A.lastOut l =
    (A.k*l.1+l.2.1+A.q*l.2.2,l.1+A.t*l.2.2) := rfl

lemma out_b (T : GS h 1) :
    (scalar h).prodMap (scalar h) (A.model.act 0 A.e.b T) = A.firstOut (A.read T) := by
  rw [A.firstOut_apply,A.read_apply]
  apply Prod.ext
  · change scalar h ((A.model.act 0 A.e.b T).1) = _
    rw [Model.act_fst]
    simp only [model,map_add,map_smul,A.e.bx,A.e.by0,smul_eq_mul]
    ring
  · change scalar h ((A.model.act 0 A.e.b T).2) = _
    rw [Model.act_snd]
    simp only [model,map_add,map_smul,A.e.bx,A.e.by0,A.e.bz,smul_eq_mul]
    ring

lemma out_a (T : GS h 1) :
    (scalar h).prodMap (scalar h) (A.model.act 0 A.e.a T) = A.lastOut (A.read T) := by
  rw [A.lastOut_apply,A.read_apply]
  apply Prod.ext
  · change scalar h ((A.model.act 0 A.e.a T).1) = _
    rw [Model.act_fst]
    simp only [model,map_add,map_smul,A.e.ax,A.e.ay,smul_eq_mul]
    ring
  · change scalar h ((A.model.act 0 A.e.a T).2) = _
    rw [Model.act_snd]
    simp only [model,map_add,map_smul,A.e.ax,A.e.ay,A.e.az,smul_eq_mul]
    ring

lemma send_zero (P Q : GS h 1) :
    (scalar h).prodMap (scalar h) (A.model.send 0 (P,Q)) =
      A.firstOut (A.read P) + A.lastOut (A.read Q) := by
  rw [Model.send_apply,map_add,show A.model.e = A.e by rfl,A.out_b,A.out_a]

def emit (i : Bi) (u v : Letter) : Bi :=
  A.firstOut (nz i • u - A.ny i • v) +
  A.lastOut ((A.r*A.nx i + A.k*A.ny i) • v - A.ny i • u)


lemma emit_final (i : Bi) (P Q : GS h 1) :
    (scalar h).prodMap (scalar h)
      (A.model.send 0 (A.model.adj (A.model.next (A.model.bin i)) (P,Q))) =
      A.emit i (A.read P) (A.read Q) := by
  have hx : ev (A.succAt i) A.e.x = A.nx i := (ev_comm _ _).trans (A.e.point_x _ _ _)
  have hy : ev (A.succAt i) A.e.y = A.ny i := (ev_comm _ _).trans (A.e.point_y _ _ _)
  have hz : ev (A.succAt i) z = nz i := (ev_comm _ _).trans (A.e.point_z _ _ _)
  rw [A.next_bin,Model.adj_apply,A.send_zero,show A.model.a = A.r • A.e.x + A.k • A.e.y by rfl,
    show A.model.b = A.e.y by rfl,show A.model.c = z by rfl]
  simp only [map_add,map_smul,map_sub,smul_eq_mul,hx,hy,hz,emit]

lemma send_one (P Q : GS h 2) :
    A.model.send 1 (P,Q) =
      (A.r • cut h 1 A.e.x P + A.p • cut h 1 z P +
       (A.k • cut h 1 A.e.x Q + cut h 1 A.e.y Q + A.q • cut h 1 z Q),
       cut h 1 z P + (cut h 1 A.e.x Q + A.t • cut h 1 z Q)) := by
  rw [Model.send_apply]
  apply Prod.ext <;>
    simp only [Prod.fst_add,Prod.snd_add,Model.act_fst,Model.act_snd,model,map_add,
      map_smul,A.e.bx,A.e.by0,A.e.bz,A.e.ax,A.e.ay,A.e.az,smul_eq_mul] <;> module

/-- Two complementary directions in the kernel of middle contraction. -/
def valMode : Six := (0,0,1,0)
def derMode : Six := (0,0,0,1)

lemma val_P : A.letterP valMode = (-A.t,-A.d,1) := by
  simp only [letterP,px,py,qx,valMode,Prod.fst_zero,Prod.snd_zero,d]
  ext <;> ring

lemma val_Q : A.letterQ valMode = 0 := by simp [letterQ,qx,qy,valMode]

lemma der_Q : A.letterQ derMode = (-A.t,-A.d,1) := by
  simp only [letterQ,qx,qy,derMode,Prod.fst_zero,Prod.snd_zero,d]
  ext <;> ring

def hX (i j : Bi) := -i.2 * A.wy j
def hY (i j : Bi) := -i.2 * A.wz j
def kX (i j : Bi) :=
  (A.r*i.1+A.k*i.2)*A.wy j-i.2*(A.r*A.wx j+A.k*A.wy j)
def kY (i j : Bi) := (A.r*i.1+A.k*i.2)*A.wz j-i.2*A.wy j

lemma stage (i j : Bi) :
    A.model.adj (A.model.bin i) (A.model.act 2 (A.aux j) Z.val) =
      (A.hX i j • cut h 2 A.e.x Z.val + A.hY i j • cut h 2 A.e.y Z.val,
       A.kX i j • cut h 2 A.e.x Z.val + A.kY i j • cut h 2 A.e.y Z.val) := by
  have hz : cut h 2 z Z.val = 0 := LinearMap.mem_ker.mp Z.property
  rw [Model.adj_apply,Model.act_fst,Model.act_snd]
  have h₁ : ev (A.aux j) A.e.x = A.wx j := (ev_comm _ _).trans (A.e.point_x _ _ _)
  have h₂ : ev (A.aux j) A.e.y = A.wy j := (ev_comm _ _).trans (A.e.point_y _ _ _)
  have h₃ : ev (A.aux j) z = A.wz j := (ev_comm _ _).trans (A.e.point_z _ _ _)
  have hx : ev (A.model.bin i) A.e.x = i.1 := A.model.bin_x i
  have hy : ev (A.model.bin i) A.e.y = i.2 := A.model.bin_y i
  rw [show A.model.a = A.r • A.e.x + A.k • A.e.y by rfl,
    show A.model.b = A.e.y by rfl,show A.model.c = z by rfl,show A.model.e = A.e by rfl]
  simp only [map_add,map_smul,smul_eq_mul,hx,hy,A.model.bin_z,h₁,h₂,h₃,
    hz,smul_zero,add_zero,hX,hY,kX,kY]
  apply Prod.ext <;> dsimp only <;> module

def inner₁ (i j : Bi) (x : Six) : Letter :=
  A.r • (A.hX i j • A.letterJ x + A.hY i j • A.letterK x) +
    A.p • (A.hX i j • extB x.1 + A.hY i j • extB x.2.1) +
    (A.k • (A.kX i j • A.letterJ x + A.kY i j • A.letterK x) +
      (A.kX i j • A.letterP x + A.kY i j • A.letterQ x) +
      A.q • (A.kX i j • extB x.1 + A.kY i j • extB x.2.1))

def inner₂ (i j : Bi) (x : Six) : Letter :=
  A.hX i j • extB x.1 + A.hY i j • extB x.2.1 +
    (A.kX i j • A.letterJ x + A.kY i j • A.letterK x +
      A.t • (A.kX i j • extB x.1 + A.kY i j • extB x.2.1))

def test (i j : Bi) (x : Six) := A.emit i (A.inner₁ i j x) (A.inner₂ i j x)

lemma test_eval (i j : Bi) :
    A.model.test (A.model.bin i) (A.aux j) Z.val = A.test i j (A.input Z) := by
  rw [Model.test_apply,A.stage Z i j,A.send_one,A.emit_final]
  have hu := A.read_U Z
  have hv := A.read_V Z
  have hp := A.read_P Z
  have hq := A.read_Q Z
  have hk := A.read_K Z
  have hj := A.read_J Z
  simp only [U,Vv,P,Q,J,K,after,LinearMap.comp_apply] at hu hv hp hq hk hj
  simp only [test,inner₁,inner₂,map_add,map_smul,hu,hv,hp,hq,hk,hj]

def Fails : Prop := ∀ i j, Dep (A.test i j) (A.test j i)

lemma failure (hn : ¬ dim h 5 ≤ 2) : A.Fails := by
  intro i j
  obtain ⟨p,q,hpq,he⟩ := A.columns.failure hn i j
  refine ⟨p,q,hpq,fun x => ?_⟩
  obtain ⟨Z,rfl⟩ := A.input_surj x
  rw [← A.test_eval,← A.test_eval]
  have hh := he Z
  rw [show A.columns.w i = A.aux i by rfl,show A.columns.w j = A.aux j by rfl] at hh
  exact hh

end DoubleChart

end
end PU2.QR3.G10NoPlane
