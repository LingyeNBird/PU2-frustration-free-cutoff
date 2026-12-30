module

public import PU2.QutritRank3CubicLifting

@[expose] public section


/-!
# Dual coordinates adapted to the binary plane

The physical basis is b,a,d. The dual basis is x,y,z and the binary
plane is spanned by b,a. The entries in a relation can be read one row
or column at a time without identifying the physical space with its
conjugate dual.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

variable {a b d : V} {R S : Pair}

structure Axes (z : V) where
  b : V
  a : V
  d : V
  x : V
  y : V
  bx : ev b x = 1
  by0 : ev b y = 0
  bz : ev b z = 0
  ax : ev a x = 0
  ay : ev a y = 1
  az : ev a z = 0
  dx : ev d x = 0
  dy : ev d y = 0
  dz : ev d z = 1

namespace Axes

lemma of_forms (hi : LinearIndependent ℂ ![x,y,z]) : ∃ E : Axes z, E.x = x ∧ E.y = y := by
  let f : Frame := ⟨x,y,z,hi⟩
  obtain ⟨b,bx,by0,bz⟩ := f.values 1 0 0
  obtain ⟨a,ax,ay,az⟩ := f.values 0 1 0
  obtain ⟨d,dx,dy,dz⟩ := f.values 0 0 1
  exact ⟨⟨b,a,d,x,y,bx,by0,bz,ax,ay,az,dx,dy,dz⟩,rfl,rfl⟩

lemma of_dual (hz : z ≠ 0) (bx : ev b x = 1) (by0 : ev b y = 0) (bz : ev b z = 0)
    (ax : ev a x = 0) (ay : ev a y = 1) (az : ev a z = 0) :
    ∃ E : Axes z, E.b = b ∧ E.a = a ∧ E.x = x ∧ E.y = y := by
  have hi : LinearIndependent ℂ ![x,y,z] := by
    apply triple_of_cancel
    intro r s t he
    have hr := congrArg (ev b) he
    have hs := congrArg (ev a) he
    simp only [map_add,map_smul,bx,by0,bz,ax,ay,az,mul_zero,smul_eq_mul,mul_one,
      zero_add,add_zero,map_zero] at hr hs
    rw [hr,hs,zero_smul,zero_smul,zero_add,zero_add] at he
    exact ⟨hr,hs,(smul_eq_zero.mp he).resolve_right hz⟩
  obtain ⟨d,dx,dy,dz⟩ := (Frame.mk x y z hi).values 0 0 1
  exact ⟨⟨b,a,d,x,y,bx,by0,bz,ax,ay,az,dx,dy,dz⟩,rfl,rfl,rfl,rfl⟩

lemma xb (E : Axes z) : ev E.x E.b = 1 := (ev_comm _ _).trans E.bx
lemma xa (E : Axes z) : ev E.x E.a = 0 := (ev_comm _ _).trans E.ax
lemma xd (E : Axes z) : ev E.x E.d = 0 := (ev_comm _ _).trans E.dx
lemma yb (E : Axes z) : ev E.y E.b = 0 := (ev_comm _ _).trans E.by0
lemma ya (E : Axes z) : ev E.y E.a = 1 := (ev_comm _ _).trans E.ay
lemma yd (E : Axes z) : ev E.y E.d = 0 := (ev_comm _ _).trans E.dy
lemma zb (E : Axes z) : ev z E.b = 0 := (ev_comm _ _).trans E.bz
lemma za (E : Axes z) : ev z E.a = 0 := (ev_comm _ _).trans E.az
lemma zd (E : Axes z) : ev z E.d = 1 := (ev_comm _ _).trans E.dz

lemma nb (E : Axes z) : E.b ≠ 0 := Pencil.nonzero_ev (by rw [E.bx]; exact one_ne_zero : ev E.b E.x ≠ 0)
lemma na (E : Axes z) : E.a ≠ 0 := Pencil.nonzero_ev (by rw [E.ay]; exact one_ne_zero : ev E.a E.y ≠ 0)
lemma nd (E : Axes z) : E.d ≠ 0 := Pencil.nonzero_ev (by rw [E.dz]; exact one_ne_zero : ev E.d z ≠ 0)
lemma nx (E : Axes z) : E.x ≠ 0 := Pencil.nonzero_ev (by rw [E.xb]; exact one_ne_zero : ev E.x E.b ≠ 0)
lemma ny (E : Axes z) : E.y ≠ 0 := Pencil.nonzero_ev (by rw [E.ya]; exact one_ne_zero : ev E.y E.a ≠ 0)
lemma nz (E : Axes z) : z ≠ 0 := Pencil.nonzero_ev (by rw [E.zd]; exact one_ne_zero : ev z E.d ≠ 0)

def phys (E : Axes z) : Frame where
  a := E.b
  b := E.a
  c := E.d
  li := by
    apply triple_of_cancel
    intro r s t he
    have h₁ := congrArg (ev E.x) he
    have h₂ := congrArg (ev E.y) he
    have h₃ := congrArg (ev z) he
    simp only [map_add,map_smul,E.xb,E.xa,E.xd,E.yb,E.ya,E.yd,E.zb,E.za,E.zd,
      mul_zero,smul_eq_mul,mul_one,zero_add,add_zero,map_zero] at h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩

def forms (E : Axes z) : Frame where
  a := E.x
  b := E.y
  c := z
  li := by
    apply triple_of_cancel
    intro r s t he
    have h₁ := congrArg (ev E.b) he
    have h₂ := congrArg (ev E.a) he
    have h₃ := congrArg (ev E.d) he
    simp only [map_add,map_smul,E.bx,E.by0,E.bz,E.ax,E.ay,E.az,E.dx,E.dy,E.dz,
      mul_zero,smul_eq_mul,mul_one,zero_add,add_zero,map_zero] at h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩

lemma eq (E : Axes z) (hb : ev E.b u = ev E.b v) (ha : ev E.a u = ev E.a v)
    (hd : ev E.d u = ev E.d v) : u = v := QSkew.frame_eq E.phys hb ha hd

lemma zero (E : Axes z) (hb : ev E.b u = 0) (ha : ev E.a u = 0) (hd : ev E.d u = 0) :
    u = 0 := E.eq (hb.trans (map_zero _).symm) (ha.trans (map_zero _).symm) (hd.trans (map_zero _).symm)

lemma expand (E : Axes z) (u : V) :
    u = ev E.b u • E.x + ev E.a u • E.y + ev E.d u • z := by
  apply E.eq <;>
    simp only [map_add,map_smul,E.bx,E.by0,E.bz,E.ax,E.ay,E.az,E.dx,E.dy,E.dz,
      mul_zero,smul_eq_mul,mul_one,zero_add,add_zero]

lemma pair_eq (E : Axes z) (hb : firstEval E.b R = firstEval E.b S)
    (ha : firstEval E.a R = firstEval E.a S) (hd : firstEval E.d R = firstEval E.d S) :
    R = S := QSkew.rows_eq E.phys hb ha hd

lemma pair_rows (E : Axes z) (J : Pair) :
    J = tensorVecQ E.x (firstEval E.b J) + tensorVecQ E.y (firstEval E.a J) +
      tensorVecQ z (firstEval E.d J) := by
  apply E.pair_eq <;>
    simp only [map_add,firstEval_tensor,E.bx,E.by0,E.bz,E.ax,E.ay,E.az,E.dx,E.dy,E.dz,
      zero_smul,one_smul,zero_add,add_zero]


def point (E : Axes z) (r s t : ℂ) : V := r • E.b + s • E.a + t • E.d

lemma point_x (E : Axes z) (r s t : ℂ) : ev E.x (E.point r s t) = r := by
  simp [point,E.xb,E.xa,E.xd]

lemma point_y (E : Axes z) (r s t : ℂ) : ev E.y (E.point r s t) = s := by
  simp [point,E.yb,E.ya,E.yd]

lemma point_z (E : Axes z) (r s t : ℂ) : ev z (E.point r s t) = t := by
  simp [point,E.zb,E.za,E.zd]

lemma point_eval (E : Axes z) (r s t : ℂ) (u : V) :
    ev (E.point r s t) u = r * ev E.b u + s * ev E.a u + t * ev E.d u := by
  rw [ev_comm,point,map_add,map_add,map_smul,map_smul,map_smul,ev_comm u E.b,ev_comm u E.a,
    ev_comm u E.d,smul_eq_mul,smul_eq_mul,smul_eq_mul]

lemma point_first (E : Axes z) (r s t : ℂ) (J : Pair) :
    firstEval (E.point r s t) J =
      r • firstEval E.b J + s • firstEval E.a J + t • firstEval E.d J := by
  rw [← rows_apply,point,map_add,map_add,map_smul,map_smul,map_smul]
  rfl

lemma point_ne (E : Axes z) {r s t : ℂ} (hn : r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0) :
    E.point r s t ≠ 0 := by
  intro he
  have hh := triple_cancel E.phys.li (a := r) (b := s) (c := t) he
  exact hn.elim (· hh.1) (fun h => h.elim (· hh.2.1) (· hh.2.2))

def normalized (E : Axes z) (J : Pair) : Pair :=
  J - ev E.d (firstEval E.d J) • tensorVecQ z z

lemma normalized_mem (E : Axes z) (A : Square h z) (hr : R ∈ rowSpaceQ h) :
    E.normalized R ∈ rowSpaceQ h :=
  Submodule.sub_mem _ hr (Submodule.smul_mem _ _ A.row)

lemma norm_b (E : Axes z) (R : Pair) :
    firstEval E.b (E.normalized R) = firstEval E.b R := by
  rw [normalized,map_sub,map_smul,firstEval_tensor,E.bz,zero_smul,smul_zero,sub_zero]

lemma norm_a (E : Axes z) (R : Pair) :
    firstEval E.a (E.normalized R) = firstEval E.a R := by
  rw [normalized,map_sub,map_smul,firstEval_tensor,E.az,zero_smul,smul_zero,sub_zero]

lemma norm_lb (E : Axes z) (R : Pair) :
    lastEval E.b (E.normalized R) = lastEval E.b R := by
  rw [normalized,map_sub,map_smul,lastEval_tensor,E.bz,zero_smul,smul_zero,sub_zero]

lemma norm_la (E : Axes z) (R : Pair) :
    lastEval E.a (E.normalized R) = lastEval E.a R := by
  rw [normalized,map_sub,map_smul,lastEval_tensor,E.az,zero_smul,smul_zero,sub_zero]

lemma norm_d (E : Axes z) (R : Pair) :
    ev E.d (firstEval E.d (E.normalized R)) = 0 := by
  rw [normalized,map_sub,map_smul,firstEval_tensor,E.dz,one_smul,map_sub,map_smul,E.dz,
    smul_eq_mul,mul_one,sub_self]

lemma norm_row (E : Axes z) (R : Pair) :
    firstEval E.d (E.normalized R) =
      ev E.b (firstEval E.d R) • E.x + ev E.a (firstEval E.d R) • E.y := by
  rw [normalized,map_sub,map_smul,firstEval_tensor,E.dz,one_smul,sub_eq_iff_eq_add]
  exact E.expand _

lemma table_normal (E : Axes z) (T : Table h z R S) :
    Table h z (E.normalized R) (E.normalized S) := by
  refine ⟨T.sq,E.normalized_mem T.sq T.fst,E.normalized_mem T.sq T.snd,?_⟩
  intro r s t he
  let j := ev E.d (firstEval E.d R)
  let k := ev E.d (firstEval E.d S)
  have hh : (r - s*j - t*k) • tensorVecQ z z + s • R + t • S = 0 := by
    rw [← he]
    simp only [normalized,sub_smul,mul_smul,smul_sub,j,k]
    abel
  obtain ⟨ha,hb,hc⟩ := T.cancel _ _ _ hh
  rw [hb,hc,zero_mul,zero_mul,sub_zero,sub_zero] at ha
  exact ⟨ha,hb,hc⟩

lemma pair_left_two (E : Axes z) {M N : Pair} {r s : V} (hm : M ∈ rowSpaceQ h)
    (he : firstEval E.b M = r) (he' : firstEval E.a M = s)
    (hn : N ∈ rowSpaceQ h)
    (hf : firstEval E.b N = r) (hf' : firstEval E.a N = s)
    (A : Square h z) : ∃ c : ℂ, c • tensorVecQ z z = M - N := by
  apply A.base.proportional A.nz (silent_left A.row) A.factor.nz
  have hr : firstEval E.b (M-N) = 0 := by rw [map_sub,he,hf,sub_self]
  have hs : firstEval E.a (M-N) = 0 := by rw [map_sub,he',hf',sub_self]
  refine ⟨Submodule.sub_mem _ hm hn,?_⟩
  intro u hu
  rw [E.pair_rows (M-N),hr,hs,tensor_zero_r,tensor_zero_r,zero_add,zero_add,product_eval,
    hu,zero_mul]

end Axes

end
end QR3
end PU2
