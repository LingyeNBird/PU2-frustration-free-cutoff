module

public import PU2.QutritRank3G10NoPlaneModelsRoots
public import PU2.QutritRank3G10NoPlaneModelsChord

@[expose] public section


/-!
# Two distinct binary edges in independent coordinates

Let X,Y be the coordinates on the incoming site, and x,y those on
the outgoing site. We absorb the diagonal last entries into the two
frames separately. The residual coefficients on the mixed entries
are units. After scaling the first frame the equations are
X x = z y + B Y z and Y y = z x + D X z. On the binary plane the
matrix of the change of frame is invertible.
-/

namespace PU2.QR3.G10NoPlane
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z : V}

variable {e f : Axes z} {R S R' S' : Pair}

def Match (f e : Axes z) (R S : Pair) : Prop :=
  value f.b e.b R = value f.b e.b S ∧ value f.b e.a R = value f.b e.a S ∧
  value f.b e.d R = value f.b e.d S ∧ value f.a e.b R = value f.a e.b S ∧
  value f.a e.a R = value f.a e.a S ∧ value f.a e.d R = value f.a e.d S ∧
  value f.d e.b R = value f.d e.b S ∧ value f.d e.a R = value f.d e.a S

lemma value_tensor (x y u v : V) : value x y (tensorVecQ u v) = ev x u * ev y v := by
  rw [value_apply,firstEval_tensor,map_smul,smul_eq_mul]

lemma Match.square (H : Match f e R S) :
    R - (value f.d e.d R - value f.d e.d S) • tensorVecQ z z = S := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := H
  apply pair_by_entries f e <;> rintro v (rfl|rfl|rfl) <;>
    simp only [map_sub,map_smul,smul_eq_mul,value_tensor,f.bz,f.az,f.dz,e.bz,e.az,e.dz,
      h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈] <;> ring

lemma replace_table (T : Table h z R S) (H : Match f e R R') (K : Match f e S S') :
    Table h z R' S' := by
  rw [← H.square,← K.square]
  exact subtract_square T _ _

lemma axes_shift (f : Axes z) (a b r s : ℂ) (hr : r ≠ 0) (hs : s ≠ 0) :
    ∃ g : Axes z, g.x = r • (f.x + a • z) ∧ g.y = s • (f.y + b • z) := by
  apply Axes.of_forms
  apply triple_of_cancel
  intro u v t he
  have hh : (u*r) • f.x + (v*s) • f.y + (t+u*r*a+v*s*b) • z = 0 := by
    linear_combination (norm := module) he
  obtain ⟨h₁,h₂,h₃⟩ := triple_cancel f.forms.li hh
  change t+u*r*a+v*s*b = 0 at h₃
  rw [h₁,h₂,zero_mul,zero_mul,add_zero,add_zero] at h₃
  exact ⟨(mul_eq_zero.mp h₁).resolve_right hr,(mul_eq_zero.mp h₂).resolve_right hs,h₃⟩

/-- Ordered split chart. The entries of the symmetric evaluation are
X, -z, Y in that order. -/
structure Split (h : TwoQuditOp 3) (z : V) where
  f : Axes z
  e : Axes z
  B : ℂ
  D : ℂ
  B0 : B ≠ 0
  D0 : D ≠ 0
  tab : Table h z (row e f.x (-z) (-(B • f.y))) (row e (-z) f.y (-(D • f.x)))
  hp : NoPred h
  hs : NoSucc h


namespace Rectangle
variable (A : Rectangle h z)
include A

set_option maxHeartbeats 600000 in
/-- The four shifts remove entries independently on the source
and target sides. -/
theorem split (hp : NoPred h) (hs : NoSucc h) : Nonempty (Split h z) := by
  let r := -value A.f.d A.e.a A.R
  let s := -value A.f.d A.e.b A.S
  let u := -value A.f.a A.e.d A.R
  let v := -value A.f.b A.e.d A.S
  have hr : r ≠ 0 := neg_ne_zero.mpr (A.inR hp)
  have hs' : s ≠ 0 := neg_ne_zero.mpr (A.inS hp)
  have hu : u ≠ 0 := neg_ne_zero.mpr (A.outR hs)
  have hv : v ≠ 0 := neg_ne_zero.mpr (A.outS hs)
  obtain ⟨e,hx,hy⟩ := axes_shift A.e (value A.f.b A.e.d A.R) (value A.f.a A.e.d A.S)
    1 1 one_ne_zero one_ne_zero
  obtain ⟨f,hX,hY⟩ := axes_shift A.f (value A.f.d A.e.b A.R) (value A.f.d A.e.a A.S)
    r⁻¹ s⁻¹ (inv_ne_zero hr) (inv_ne_zero hs')
  let B := u*s*r⁻¹
  let D := v*r*s⁻¹
  have hB : B ≠ 0 := mul_ne_zero (mul_ne_zero hu hs') (inv_ne_zero hr)
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hv hr) (inv_ne_zero hs')
  refine ⟨⟨f,e,B,D,hB,hD,?_,hp,hs⟩⟩
  apply replace_table (f := A.f) (e := A.e)
    (OnlySquare.scale A.tab (inv_ne_zero hr) (inv_ne_zero hs'))
  · unfold Match row
    simp only [map_add,map_neg,map_smul,value_tensor,hX,hY,hx,hy,A.f.bx,A.f.by0,
      A.f.bz,A.f.ax,A.f.ay,A.f.az,A.f.dx,A.f.dy,A.f.dz,A.e.bx,A.e.by0,A.e.bz,
      A.e.ax,A.e.ay,A.e.az,A.e.dx,A.e.dy,A.e.dz,smul_eq_mul,A.r₀,A.r₁,A.r₂,A.r₃,
      one_mul,mul_one,zero_mul,mul_zero,add_zero,zero_add,neg_zero]
    unfold B
    simp only [show value A.f.d A.e.a A.R = -r from (neg_neg _).symm,
      show value A.f.a A.e.d A.R = -u from (neg_neg _).symm]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> first | trivial | field_simp
  · unfold Match row
    simp only [map_add,map_neg,map_smul,value_tensor,hX,hY,hx,hy,A.f.bx,A.f.by0,
      A.f.bz,A.f.ax,A.f.ay,A.f.az,A.f.dx,A.f.dy,A.f.dz,A.e.bx,A.e.by0,A.e.bz,
      A.e.ax,A.e.ay,A.e.az,A.e.dx,A.e.dy,A.e.dz,smul_eq_mul,A.s₀,A.s₁,A.s₂,A.s₃,
      one_mul,mul_one,zero_mul,mul_zero,add_zero,zero_add,neg_zero]
    unfold D
    simp only [show value A.f.d A.e.b A.S = -s from (neg_neg _).symm,
      show value A.f.b A.e.d A.S = -v from (neg_neg _).symm]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> first | trivial | field_simp

end Rectangle

namespace Split
variable (A : Split h z)

def model : Model h z where
  e := A.e
  a := A.f.x
  b := -z
  c := A.f.y
  p := -(A.B • A.f.y)
  q := -(A.D • A.f.x)
  ind := by
    apply triple_of_cancel
    intro r s t he
    have hh : r • A.f.x + t • A.f.y + (-s) • z = 0 := by
      linear_combination (norm := module) he
    obtain ⟨hr,ht,hs⟩ := triple_cancel A.f.forms.li hh
    exact ⟨hr,neg_eq_zero.mp hs,ht⟩
  tab := A.tab
  hp := A.hp
  hs := A.hs

def a := ev A.e.b A.f.x
def b := ev A.e.a A.f.x
def c := ev A.e.b A.f.y
def d := ev A.e.a A.f.y
def p := ev A.e.d A.f.x
def q := ev A.e.d A.f.y
def delta := A.a * A.d - A.b * A.c

lemma formX : A.f.x = A.a • A.e.x + A.b • A.e.y + A.p • z := A.e.expand _
lemma formY : A.f.y = A.c • A.e.x + A.d • A.e.y + A.q • z := A.e.expand _

lemma evalX (u : V) : ev u A.f.x =
    A.a * ev u A.e.x + A.b * ev u A.e.y + A.p * ev u z := by
  rw [A.formX]
  simp only [map_add,map_smul,smul_eq_mul]

lemma evalY (u : V) : ev u A.f.y =
    A.c * ev u A.e.x + A.d * ev u A.e.y + A.q * ev u z := by
  rw [A.formY]
  simp only [map_add,map_smul,smul_eq_mul]

lemma edge (u v : V) : tensorVecQ u v ∈ opKerQ h ↔
    ev u z * ev v z = 0 ∧
    ev u A.f.x * ev v A.e.x - ev u z * ev v A.e.y - A.B * ev u A.f.y * ev v z = 0 ∧
    ev u A.f.y * ev v A.e.y - ev u z * ev v A.e.x - A.D * ev u A.f.x * ev v z = 0 := by
  rw [A.tab.edge,row_eval,row_eval,ev_comm z u,ev_comm z v]
  simp only [map_neg,map_smul,smul_eq_mul,neg_mul,sub_eq_add_neg]
  rw [add_comm (-(ev u z * ev v A.e.x))]

lemma a0 : A.a ≠ 0 := by
  intro he
  apply no_loop A.tab.sq.base.finite A.e.nb
  rw [A.edge]
  change ev A.e.b A.f.x = 0 at he
  simp [A.e.bz,A.e.by0,he]

lemma d0 : A.d ≠ 0 := by
  intro he
  apply no_loop A.tab.sq.base.finite A.e.na
  rw [A.edge]
  change ev A.e.a A.f.y = 0 at he
  simp [A.e.az,A.e.ax,he]

lemma delta0 : A.delta ≠ 0 := by
  intro he
  obtain ⟨x,y,hn,hx,hy⟩ := kernel_two (show A.a*A.d-A.b*A.c = 0 from he)
  let v := A.e.point x y 0
  have hv : v ≠ 0 := A.e.point_ne (hn.imp id Or.inl)
  have hh : ev A.f.x v = 0 := by
    rw [ev_comm,A.evalX,ev_comm v A.e.x,ev_comm v A.e.y,ev_comm v z,
      A.e.point_x,A.e.point_y,A.e.point_z,mul_zero,add_zero,hx]
  have hk : ev A.f.y v = 0 := by
    rw [ev_comm,A.evalY,ev_comm v A.e.x,ev_comm v A.e.y,ev_comm v z,
      A.e.point_x,A.e.point_y,A.e.point_z,mul_zero,add_zero,hy]
  exact hv (QSkew.frame_eq A.f.forms (hh.trans (map_zero _).symm) (hk.trans (map_zero _).symm)
    ((A.e.point_z x y 0).trans (map_zero _).symm))

lemma one_cross : A.b ≠ 0 ∨ A.c ≠ 0 := by
  by_contra! hh
  obtain ⟨hb,hc⟩ := hh
  change ev A.e.a A.f.x = 0 at hb
  change ev A.e.b A.f.y = 0 at hc
  apply no_two_cycle A.tab.sq.base.finite A.e.nb A.e.na <;> rw [A.edge] <;>
    simp [A.e.bz,A.e.az,A.e.by0,A.e.ax,hb,hc]


/-- The binary parametrization uses the outgoing basis. -/
def iX (u : Bi) := A.a * u.1 + A.b * u.2
def iY (u : Bi) := A.c * u.1 + A.d * u.2

lemma X_bin (u : Bi) : ev (A.model.bin u) A.f.x = A.iX u :=
  A.model.bin_eval u A.f.x |>.trans (by simp only [iX,a,b,model]; ring)

lemma Y_bin (u : Bi) : ev (A.model.bin u) A.f.y = A.iY u :=
  A.model.bin_eval u A.f.y |>.trans (by simp only [iY,c,d,model]; ring)

def succAt (r s : ℂ) : V := A.e.point (A.B*s^2) (A.D*r^2) (r*s)

lemma next_bin (u : Bi) : A.model.next (A.model.bin u) = A.succAt (A.iX u) (A.iY u) := by
  unfold Model.next Model.det
  change A.e.point (ev (A.model.bin u) (-z) * ev (A.model.bin u) (-(A.D • A.f.x)) -
      ev (A.model.bin u) A.f.y * ev (A.model.bin u) (-(A.B • A.f.y)))
    (ev (A.model.bin u) (-z) * ev (A.model.bin u) (-(A.B • A.f.y)) -
      ev (A.model.bin u) A.f.x * ev (A.model.bin u) (-(A.D • A.f.x)))
    (ev (A.model.bin u) A.f.x * ev (A.model.bin u) A.f.y - ev (A.model.bin u) (-z) ^ 2) = _
  simp only [succAt,map_neg,map_smul,A.model.bin_z,A.X_bin,A.Y_bin,smul_eq_mul]
  congr 1 <;> ring

def aux (u : Bi) := A.e.point (A.D*u.2^2) (A.B*u.1^2) (u.1*u.2)

lemma aux_column (j : Bi) : A.model.Column j (A.aux j) := by
  refine ⟨-(A.D*j.2^3 + A.B*j.1^3),?_⟩
  have hx : ev (A.aux j) A.model.e.x = A.D*j.2^2 := (ev_comm _ _).trans (A.e.point_x _ _ _)
  have hy : ev (A.aux j) A.model.e.y = A.B*j.1^2 := (ev_comm _ _).trans (A.e.point_y _ _ _)
  have hz : ev (A.aux j) z = j.1*j.2 := (ev_comm _ _).trans (A.e.point_z _ _ _)
  rw [hx,hy,hz]
  simp only [Model.left,Model.right,Model.tail,model]
  module

def columns : A.model.Columns where
  w := A.aux
  col := A.aux_column
  poly := by
    intro x hx
    exact ((Curve.smul ((Scalar.const A.D).mul ((Model.snd_param hx).pow 2))
      (Curve.const A.e.b)).add (Curve.smul ((Scalar.const A.B).mul ((Model.fst_param hx).pow 2))
      (Curve.const A.e.a))).add
        (Curve.smul ((Model.fst_param hx).mul (Model.snd_param hx)) (Curve.const A.e.d))
  nz := ⟨(1,1),by rw [aux,ev_comm,A.e.point_z]; norm_num⟩

/-- The evaluations of the normalized source and target conics. -/
def Xc (r s : ℂ) := A.a*A.B*s^2 + A.b*A.D*r^2 + A.p*r*s
def Yc (r s : ℂ) := A.c*A.B*s^2 + A.d*A.D*r^2 + A.q*r*s
def Xw (i : Bi) := A.a*A.D*i.2^2 + A.b*A.B*i.1^2 + A.p*i.1*i.2
def Yw (i : Bi) := A.c*A.D*i.2^2 + A.d*A.B*i.1^2 + A.q*i.1*i.2

lemma X_succAt (r s : ℂ) : ev (A.succAt r s) A.f.x = A.Xc r s := by
  rw [succAt,Axes.point_eval]
  unfold Xc a b p
  ring

lemma Y_succAt (r s : ℂ) : ev (A.succAt r s) A.f.y = A.Yc r s := by
  rw [succAt,Axes.point_eval]
  unfold Yc c d q
  ring

lemma X_aux (i : Bi) : ev (A.aux i) A.f.x = A.Xw i := by
  rw [aux,Axes.point_eval]
  unfold Xw a b p
  ring

lemma Y_aux (i : Bi) : ev (A.aux i) A.f.y = A.Yw i := by
  rw [aux,Axes.point_eval]
  unfold Yw c d q
  ring

/-- The two distinguished initial directions on the conic. -/
def src₁ : Bi := (-A.b,A.a)
def src₂ : Bi := (A.d,-A.c)

lemma X₁ : A.iX A.src₁ = 0 := by unfold src₁ iX; dsimp; ring
lemma Y₁ : A.iY A.src₁ = A.delta := by unfold src₁ iY delta; dsimp; ring
lemma X₂ : A.iX A.src₂ = A.delta := by unfold src₂ iX delta; dsimp; ring
lemma Y₂ : A.iY A.src₂ = 0 := by unfold src₂ iY; dsimp; ring

lemma binary₁ : tensorVecQ (A.model.bin A.src₁) A.e.b ∈ opKerQ h := by
  rw [A.edge,A.X_bin,A.X₁,A.model.bin_z,A.e.by0,A.e.bz]
  simp

lemma binary₂ : tensorVecQ (A.model.bin A.src₂) A.e.a ∈ opKerQ h := by
  rw [A.edge,A.Y_bin,A.Y₂,A.model.bin_z,A.e.ax,A.e.az]
  simp

lemma successor (u : Bi) :
    tensorVecQ (A.model.bin u) (A.succAt (A.iX u) (A.iY u)) ∈ opKerQ h := by
  rw [← A.next_bin]
  exact A.model.edge_next (A.model.bin_z u)

lemma unit₁ : tensorVecQ A.e.b (A.succAt A.a A.c) ∈ opKerQ h := by
  simpa [iX,iY,Model.bin,model,Axes.point] using A.successor (1,0)

lemma unit₂ : tensorVecQ A.e.a (A.succAt A.b A.d) ∈ opKerQ h := by
  simpa [iX,iY,Model.bin,model,Axes.point] using A.successor (0,1)

/-- The two simple binary input triples. -/
lemma triple₁ : QRecord.triple (A.model.bin A.src₁) A.e.b (A.succAt A.a A.c) ∈
    GroundSpace1DOpenQ h 3 := QRecord.triple_mem A.binary₁ A.unit₁

lemma triple₂ : QRecord.triple (A.model.bin A.src₂) A.e.a (A.succAt A.b A.d) ∈
    GroundSpace1DOpenQ h 3 := QRecord.triple_mem A.binary₂ A.unit₂

/-- A nonzero binary parameter gives a nonzero conic value, also
at the two base parameters of the rational affine chart. -/
lemma succ_ne {r s : ℂ} (hn : r ≠ 0 ∨ s ≠ 0) : A.succAt r s ≠ 0 := by
  apply A.e.point_ne
  rcases hn with h | h
  · exact Or.inr (Or.inl (mul_ne_zero A.D0 (pow_ne_zero _ h)))
  · exact Or.inl (mul_ne_zero A.B0 (pow_ne_zero _ h))

lemma aux_ne {i : Bi} (hn : i.1 ≠ 0 ∨ i.2 ≠ 0) : A.aux i ≠ 0 := by
  apply A.e.point_ne
  rcases hn with h | h
  · exact Or.inr (Or.inl (mul_ne_zero A.B0 (pow_ne_zero _ h)))
  · exact Or.inl (mul_ne_zero A.D0 (pow_ne_zero _ h))

/-- The dual conic has the simple equation XY = z². -/
lemma incoming (u : V) (i : Bi) : tensorVecQ u (A.model.bin i) ∈ opKerQ h ↔
    ev u A.f.x * i.1 = ev u z * i.2 ∧ ev u A.f.y * i.2 = ev u z * i.1 := by
  have hx : ev (A.model.bin i) A.e.x = i.1 := A.model.bin_x _
  have hy : ev (A.model.bin i) A.e.y = i.2 := A.model.bin_y _
  rw [A.edge,hx,hy,A.model.bin_z]
  simp only [mul_zero,sub_zero,sub_eq_zero,true_and]

lemma outgoing {u : V} (hu : ev u z = 0) (v : V) : tensorVecQ u v ∈ opKerQ h ↔
    ev u A.f.x * ev v A.e.x = A.B * ev u A.f.y * ev v z ∧
    ev u A.f.y * ev v A.e.y = A.D * ev u A.f.x * ev v z := by
  rw [A.edge,hu]
  simp only [zero_mul,sub_zero,sub_eq_zero,true_and]

lemma predOf (i : Bi) :
    tensorVecQ (A.f.point (i.2^2) (i.1^2) (i.1*i.2)) (A.model.bin i) ∈ opKerQ h := by
  rw [A.incoming,ev_comm _ A.f.x,ev_comm _ A.f.y,ev_comm _ z,
    A.f.point_x,A.f.point_y,A.f.point_z]
  constructor <;> ring

end Split

end
end PU2.QR3.G10NoPlane
