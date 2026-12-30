module

public import PU2.QutritRank3G10NoPlaneModelsSplit

@[expose] public section


/-!
# The double edge in symmetric coordinates

The edge a → b is written (1,0) → (0,1). We place the origin of
the affine chart at the predecessor of a. Nonbranching allows both
off-plane corners of the second relation to be normalized to one.
The construction keeps the original square covector z fixed.
-/

namespace PU2.QR3.G10NoPlane
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z : V}

/-- A tangent pencil with the two nonzero corner entries normalized. -/
structure DoubleChart (h : TwoQuditOp 3) (z : V) where
  e : Axes z
  r : ℂ
  k : ℂ
  p : ℂ
  q : ℂ
  t : ℂ
  rn : r ≠ 0
  tab : Table h z (row e (r • e.x + k • e.y) e.y (p • e.x + q • e.y))
                    (row e e.y z (e.x + t • e.y))
  hp : NoPred h
  hs : NoSucc h

namespace DoubleSeed
variable (A : DoubleSeed h z)
include A

/-- The upper right and lower left coefficients of the first relation
are adjusted using the second before translating the origin. -/
lemma normalized (hp : NoPred h) (hs : NoSucc h) :
    ∃ (R S : Pair) (m n k u v w j l : ℂ),
      Table h z R S ∧ m ≠ 0 ∧ n ≠ 0 ∧
      value A.e.b A.e.b R = n^2*A.r ∧ value A.e.b A.e.a R = 0 ∧
      value A.e.a A.e.b R = n^2*k ∧ value A.e.a A.e.a R = n^2 ∧
      value A.e.d A.e.b R = n^2*(A.r*u+k*v) ∧ value A.e.d A.e.a R = n^2*v ∧
      value A.e.b A.e.d R = n^2*A.r*u+j*m ∧
      value A.e.a A.e.d R = n^2*(k*u+v)+l*n ∧
      value A.e.b A.e.b S = 0 ∧ value A.e.b A.e.a S = 0 ∧
      value A.e.a A.e.b S = m*n ∧ value A.e.a A.e.a S = 0 ∧
      value A.e.d A.e.b S = m*n*v ∧ value A.e.d A.e.a S = n ∧
      value A.e.b A.e.d S = m ∧ value A.e.a A.e.d S = m*n*u+w*n := by
  let m := (value A.e.d A.e.a A.S)⁻¹
  let n := (value A.e.b A.e.d A.S)⁻¹
  have hm : m ≠ 0 := inv_ne_zero (A.inS hp)
  have hn : n ≠ 0 := inv_ne_zero (A.outS hs)
  let v := value A.e.d A.e.b A.S
  let u := value A.e.d A.e.b A.R / A.r
  let k := (v - value A.e.d A.e.a A.R) * m
  have hu : A.r*u = value A.e.d A.e.b A.R := mul_div_cancel₀ _ A.rn
  have h₁ : m * value A.e.d A.e.a A.S = 1 := inv_mul_cancel₀ (A.inS hp)
  have h₂ : n * value A.e.b A.e.d A.S = 1 := inv_mul_cancel₀ (A.outS hs)
  have hk : value A.e.d A.e.a A.R + k * value A.e.d A.e.a A.S = v := by
    rw [show k = (v - _) * m from rfl,mul_assoc,h₁,mul_one]
    ring
  let U := (A.tab.swap.shear (-k) one_ne_zero).swap
  let R := n^2 • ((1 : ℂ) • A.R - (-k) • A.S)
  let S := (m*n) • A.S
  have ht : Table h z R S := OnlySquare.scale U (pow_ne_zero 2 hn) (mul_ne_zero hm hn)
  let j := (value A.e.b A.e.d R - n^2*A.r*u) / m
  let l := (value A.e.a A.e.d R - n^2*(k*u+v)) / n
  let w := (value A.e.a A.e.d S - m*n*u) / n
  refine ⟨R,S,m,n,k,u,v,w,j,l,ht,hm,hn,?_,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [R,A.r₀,A.s₀]
  · simp [R,A.r₁,A.s₁]
  · simp [R,A.r₃,A.s₃]
  · simp [R,A.r₂,A.s₂]
  · rw [hu]
    simp [R,v,sub_eq_add_neg]
    ring
  · simp only [R,one_smul,map_smul,map_sub,smul_eq_mul,neg_mul,sub_neg_eq_add,hk]
  · rw [show j = _ / m from rfl,div_mul_cancel₀ _ hm]
    ring
  · rw [show l = _ / n from rfl,div_mul_cancel₀ _ hn]
    ring
  · simp [S,A.s₀]
  · simp [S,A.s₁]
  · simp [S,A.s₃]
  · simp [S,A.s₂]
  · exact map_smul _ _ _
  · simp only [S,map_smul,smul_eq_mul]
    linear_combination n * h₁
  · simp only [S,map_smul,smul_eq_mul]
    linear_combination m * h₂
  · rw [show w = _ / n from rfl,div_mul_cancel₀ _ hn]
    ring

set_option maxHeartbeats 600000 in
theorem chart (hp : NoPred h) (hs : NoSucc h) : Nonempty (DoubleChart h z) := by
  obtain ⟨R,S,m,n,k,u,v,w,j,l,T,hm,hn,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,
    g₁,g₂,g₃,g₄,g₅,g₆,g₇,g₈⟩ := A.normalized hp hs
  obtain ⟨e,hx,hy⟩ := axes_shift A.e u v m n hm hn
  refine ⟨⟨e,n^2*A.r/m^2,n*k/m,j,l,w,
    div_ne_zero (mul_ne_zero (pow_ne_zero _ hn) A.rn) (pow_ne_zero _ hm),?_,hp,hs⟩⟩
  apply replace_table (f := A.e) (e := A.e) T
  · unfold Match row
    simp only [map_add,map_smul,value_tensor,hx,hy,A.e.bx,A.e.by0,A.e.bz,
      A.e.ax,A.e.ay,A.e.az,A.e.dx,A.e.dy,A.e.dz,smul_eq_mul,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,
      mul_one,zero_mul,mul_zero,add_zero,zero_add]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> first | trivial | ring1 | field_simp
  · unfold Match row
    simp only [map_add,map_smul,value_tensor,hx,hy,A.e.bx,A.e.by0,A.e.bz,
      A.e.ax,A.e.ay,A.e.az,A.e.dx,A.e.dy,A.e.dz,smul_eq_mul,g₁,g₂,g₃,g₄,g₅,g₆,g₇,g₈,
      one_mul,mul_one,zero_mul,mul_zero,add_zero,zero_add]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> first | trivial | ring1

end DoubleSeed

namespace DoubleChart
variable (A : DoubleChart h z)

def model : Model h z where
  e := A.e
  a := A.r • A.e.x + A.k • A.e.y
  b := A.e.y
  c := z
  p := A.p • A.e.x + A.q • A.e.y
  q := A.e.x + A.t • A.e.y
  tab := A.tab
  hp := A.hp
  hs := A.hs
  ind := by
    apply triple_of_cancel
    intro x y t he
    have hh : (x*A.r) • A.e.x + (x*A.k+y) • A.e.y + t • z = 0 := by
      linear_combination (norm := module) he
    obtain ⟨hx,hy,hz⟩ := triple_cancel A.e.forms.li hh
    have h₁ := (mul_eq_zero.mp hx).resolve_right A.rn
    rw [h₁,zero_mul,zero_add] at hy
    exact ⟨h₁,hy,hz⟩

lemma edge (u v : V) : tensorVecQ u v ∈ opKerQ h ↔
    ev u z * ev v z = 0 ∧
    (A.r * ev u A.e.x + A.k * ev u A.e.y) * ev v A.e.x + ev u A.e.y * ev v A.e.y +
      (A.p * ev u A.e.x + A.q * ev u A.e.y) * ev v z = 0 ∧
    ev u A.e.y * ev v A.e.x + ev u z * ev v A.e.y +
      (ev u A.e.x + A.t * ev u A.e.y) * ev v z = 0 := by
  rw [A.tab.edge,row_eval,row_eval,ev_comm z u,ev_comm z v]
  simp only [map_add,map_smul,smul_eq_mul]

lemma edge_point (x y s a b c : ℂ) :
    tensorVecQ (A.e.point x y s) (A.e.point a b c) ∈ opKerQ h ↔
      s*c = 0 ∧ (A.r*x+A.k*y)*a + y*b + (A.p*x+A.q*y)*c = 0 ∧
      y*a+s*b+(x+A.t*y)*c = 0 := by rw [A.edge]; simp [Axes.point_eval,
        A.e.bx,A.e.by0,A.e.bz,A.e.ax,A.e.ay,A.e.az,A.e.dx,A.e.dy,A.e.dz]

def ax : Bi := (1,0)
def by' : Bi := (0,1)

def nx (i : Bi) := i.2*(i.1+A.t*i.2)
def ny (i : Bi) := i.2*(A.p*i.1+A.q*i.2) - (A.r*i.1+A.k*i.2)*(i.1+A.t*i.2)
def nz (i : Bi) := -i.2^2

def succAt (i : Bi) := A.e.point (A.nx i) (A.ny i) (nz i)

lemma next_bin (i : Bi) : A.model.next (A.model.bin i) = A.succAt i := by
  unfold Model.next Model.det
  simp only [model,Model.bin,map_smul,map_add,Axes.point_eval,A.e.bx,A.e.by0,A.e.bz,
    A.e.ax,A.e.ay,A.e.az,A.e.dx,A.e.dy,A.e.dz,smul_eq_mul,succAt,nx,ny,nz]
  congr 1 <;> ring

def wx (i : Bi) := -i.1*(A.p*i.1+i.2)
def wy (i : Bi) := (A.k*i.1+i.2)*(A.p*i.1+i.2)-A.r*i.1*(A.q*i.1+A.t*i.2)
def wz (i : Bi) := A.r*i.1^2

def aux (i : Bi) := A.e.point (A.wx i) (A.wy i) (A.wz i)

lemma aux_column (j : Bi) : A.model.Column j (A.aux j) := by
  refine ⟨A.wy j * j.2,?_⟩
  have hx : ev (A.aux j) A.model.e.x = A.wx j := (ev_comm _ _).trans (A.e.point_x _ _ _)
  have hy : ev (A.aux j) A.model.e.y = A.wy j := (ev_comm _ _).trans (A.e.point_y _ _ _)
  have hz : ev (A.aux j) z = A.wz j := (ev_comm _ _).trans (A.e.point_z _ _ _)
  rw [hx,hy,hz]
  simp only [Model.left,Model.right,Model.tail,model,wx,wy,wz]
  module

def columns : A.model.Columns where
  w := A.aux
  col := A.aux_column
  poly := by
    intro x hx
    have hf := Model.fst_param hx
    have hg := Model.snd_param hx
    have hp := ((Scalar.const A.p).mul hf).add hg
    have h₁ := ((Scalar.const (-1)).mul hf).mul hp
    simp only [neg_one_mul] at h₁
    have h₂ := ((((Scalar.const A.k).mul hf).add hg).mul hp).sub
      (((Scalar.const A.r).mul hf).mul (((Scalar.const A.q).mul hf).add
        ((Scalar.const A.t).mul hg)))
    exact ((Curve.smul h₁ (Curve.const A.e.b)).add (Curve.smul h₂ (Curve.const A.e.a))).add
      (Curve.smul ((Scalar.const A.r).mul (hf.pow 2)) (Curve.const A.e.d))
  nz := ⟨ax,by rw [aux,ev_comm,A.e.point_z]; simpa [wz,ax] using A.rn⟩

lemma binary : tensorVecQ A.e.b A.e.a ∈ opKerQ h := by
  rw [A.edge]
  simp [A.e.bz,A.e.az,A.e.by0,A.e.ax]

lemma initial : tensorVecQ A.e.d A.e.b ∈ opKerQ h := by
  rw [A.edge]
  simp [A.e.bz,A.e.by0,A.e.dx,A.e.dy]

lemma successor (i : Bi) : tensorVecQ (A.model.bin i) (A.succAt i) ∈ opKerQ h := by
  rw [← A.next_bin]
  exact A.model.edge_next (A.model.bin_z i)

lemma final_edge : tensorVecQ A.e.a (A.succAt by') ∈ opKerQ h := by
  simpa [model,Model.bin,by',Axes.point] using A.successor by'

def d := A.q-A.k*A.t
def disc := A.d^2 + A.k*A.d + A.r*A.t

lemma last_point : A.succAt by' = A.e.point A.t A.d (-1) := by
  simp [succAt,by',nx,ny,nz,d]

lemma last_ne : A.succAt by' ≠ 0 := by
  rw [A.last_point]
  exact A.e.point_ne (Or.inr (Or.inr (by norm_num)))

lemma d_or_t : A.d ≠ 0 ∨ A.t ≠ 0 := by
  by_contra! he
  have hh := A.final_edge
  rw [A.last_point,he.1,he.2] at hh
  have ht : tensorVecQ A.e.a A.e.d ∈ opKerQ h := by
    rw [Axes.point,zero_smul,zero_smul,zero_add,zero_add,tensor_scale_right] at hh
    exact ((opKerQ h).smul_mem_iff (by norm_num : (-1 : ℂ) ≠ 0)).mp hh
  exact no_three_cycle A.tab.sq.base.finite A.e.nb A.e.na A.e.nd A.binary ht A.initial

lemma bad_direction (hd : A.disc = 0) :
    tensorVecQ (A.succAt by') (A.e.point 1 A.d 0) ∈ opKerQ h := by
  rw [A.last_point,A.edge_point]
  unfold disc at hd
  exact ⟨mul_zero _,by linear_combination hd,by ring⟩

lemma bad_ne (hd : A.disc = 0) : A.d ≠ 0 := by
  intro he
  have ht := A.d_or_t.resolve_left (not_not.mpr he)
  unfold disc at hd
  rw [he] at hd
  exact (mul_ne_zero A.rn ht) (by linear_combination hd)

lemma test_aux (i j : Bi) :
    A.model.Column j (A.aux j) ∧
    (A.model.det (A.model.bin i) = nz i) := by
  refine ⟨A.aux_column j,?_⟩
  rw [← A.model.next_z,A.next_bin,succAt,ev_comm,A.e.point_z]

lemma bad_iff : A.model.det (A.succAt by') = 0 ↔ A.disc = 0 := by
  rw [A.last_point]
  simp only [Model.det,model,map_add,map_smul,smul_eq_mul,Axes.point_eval,A.e.bx,
    A.e.by0,A.e.bz,A.e.ax,A.e.ay,A.e.az,A.e.dx,A.e.dy,A.e.dz]
  unfold disc
  constructor <;> intro h₀ <;> linear_combination -h₀

/-- In the reversed chart the source is the old target. Translating
the two coordinates removes the new z x entry of the second row. -/
def revK := (A.k - A.p)/A.r + A.t
def revP := A.t - (A.p + A.d)/A.r
def revQ := -A.revK*A.d - A.t

lemma reverse_axes : ∃ f : Axes z, f.x = A.e.y + A.d • z ∧ f.y = A.e.x + A.t • z := by
  apply Axes.of_forms
  apply triple_of_cancel
  intro x y u he
  have hh : y • A.e.x + x • A.e.y + (u+x*A.d+y*A.t) • z = 0 := by
    linear_combination (norm := module) he
  obtain ⟨hy,hx,hu⟩ := triple_cancel A.e.forms.li hh
  rw [hx,hy,zero_mul,zero_mul,add_zero,add_zero] at hu
  exact ⟨hx,hy,hu⟩

lemma flipped_value (a b p : V) (u v : V) :
    value u v (flipPair (row A.e a b p)) =
      ev v a * ev u A.e.x + ev v b * ev u A.e.y + ev v p * ev u z := by
  simp only [row,map_add,flip_tensor,value_tensor]
  ring

set_option maxHeartbeats 800000 in
lemma reverse_table (f : Axes z) (hx : f.x = A.e.y + A.d • z) (hy : f.y = A.e.x + A.t • z) :
    Table (revOp h) z
      (row f (A.r⁻¹ • f.x + A.revK • f.y) f.y (A.revP • f.x + A.revQ • f.y))
      (row f f.y z (f.x + (-A.d) • f.y)) := by
  have T := (A.tab.reverse.swap.shear (-(A.t-A.p/A.r)) (inv_ne_zero A.rn)).swap
  have hr := A.rn
  apply replace_table (f := A.e) (e := A.e) T
  · unfold Match
    simp only [map_smul,map_sub,flipped_value]
    simp only [value_apply,row_eval,smul_eq_mul,hx,hy,map_smul,
      map_add,A.e.bx,A.e.by0,A.e.bz,A.e.ax,A.e.ay,A.e.az,A.e.dx,A.e.dy,A.e.dz,
      revP,revQ,revK,d,one_mul,mul_one,zero_mul,mul_zero,add_zero,zero_add]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> first | ring1 | (field_simp; ring)
  · unfold Match
    simp only [flipped_value]
    simp only [value_apply,row_eval,smul_eq_mul,hx,hy,map_smul,
      map_add,A.e.bx,A.e.by0,A.e.bz,A.e.ax,A.e.ay,A.e.az,A.e.dx,A.e.dy,A.e.dz,
      one_mul,mul_one,zero_mul,mul_zero,add_zero,zero_add]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> first | trivial | ring1

def reverse : DoubleChart (revOp h) z where
  e := A.reverse_axes.choose
  r := A.r⁻¹
  k := A.revK
  p := A.revP
  q := A.revQ
  t := -A.d
  rn := inv_ne_zero A.rn
  tab := A.reverse_table _ A.reverse_axes.choose_spec.1 A.reverse_axes.choose_spec.2
  hp := (noPred_rev _).mpr A.hs
  hs := (noSucc_rev _).mpr A.hp

lemma reverse_d : A.reverse.d = -A.t := by
  change A.revQ - A.revK*(-A.d) = -A.t
  unfold revQ
  ring

lemma reverse_disc : A.reverse.disc = (A.p*A.t-A.q)/A.r := by
  rw [disc,A.reverse_d]
  change (-A.t)^2 + A.revK * (-A.t) + A.r⁻¹ * (-A.d) = _
  unfold revK d
  ring

lemma reverse_alignment (he : A.reverse.p = 0) (hf : A.reverse.q = 0) :
    A.t*A.r = A.p+A.d ∧ A.revK * A.d = -A.t := by
  change A.t - (A.p+A.d)/A.r = 0 at he
  change -A.revK*A.d - A.t = 0 at hf
  exact ⟨(eq_div_iff A.rn).mp (sub_eq_zero.mp he),by linear_combination -hf⟩

end DoubleChart

end
end PU2.QR3.G10NoPlane
