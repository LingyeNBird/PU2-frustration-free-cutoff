module

public import PU2.QutritRank4RegularCubics

@[expose] public section


/-!
# The right actions on the residual quartic tests

Here the rules read yy = a xy + b xx, zx = yz + m xx + n xy,
zz = 0. The three functionals obtained by appending x, y or z to
the cubic list can all be computed from the six quartic coordinates.
The formulas below are over the ground field. They do not require a
choice of root.
-/

namespace PU2
namespace QSkew
noncomputable section

structure Six where
  s : ℂ
  t : ℂ
  j : ℂ
  r : ℂ
  l : ℂ
  w : ℂ

namespace Six

def step (a b : ℂ) (d : Six) : Six :=
  ⟨d.t,a*d.t+b*d.s,d.r,a*d.r+b*d.j,d.w,a*d.w+b*d.l⟩

def xzx (m n : ℂ) (d : Six) : ℂ := d.r + m*d.s + n*d.t
def zxx (a b m n : ℂ) (d : Six) : ℂ :=
  a*d.r+b*d.j+m*d.t+n*(a*d.t+b*d.s)+m*d.s+n*d.t
def zxy (a b m n : ℂ) (d : Six) : ℂ := d.w+m*d.t+n*(a*d.t+b*d.s)
def zyy (a b m n : ℂ) (d : Six) : ℂ := a*d.zxy a b m n + b*d.zxx a b m n
def zyz (a b m n : ℂ) (d : Six) : ℂ := -(m*d.zxx a b m n) - n*d.zxy a b m n

def rx (a b m n : ℂ) (d : Six) : Six :=
  ⟨d.s,d.t,d.xzx m n,(d.step a b).xzx m n,d.zxy a b m n,(d.step a b).zxy a b m n⟩

def ry (a b m n : ℂ) (d : Six) : Six :=
  ⟨d.t,a*d.t+b*d.s,d.l,d.w,d.zyy a b m n,(d.step a b).zyy a b m n⟩

def rz (a b m n : ℂ) (d : Six) : Six :=
  ⟨d.j,d.r,0,0,d.zyz a b m n,(d.step a b).zyz a b m n⟩

def mixError (a b m n : ℂ) (d : Six) : ℂ :=
  (d.rx a b m n).zyz a b m n - (d.rz a b m n).zyy a b m n -
    m*(d.rx a b m n).zxy a b m n - n*(d.ry a b m n).zxy a b m n

def sqError (a b m n : ℂ) (d : Six) : ℂ := (d.rz a b m n).zyz a b m n

end Six

variable {E : Type*} [Ring E] [Algebra ℂ E] {x y z : E} {f : E →ₗ[ℂ] ℂ}
    {a b m n : ℂ} {d : Six}

abbrev Small (x y z : E) (a b m n : ℂ) := Regular x y z a b 0 1 0 0 m n 0 0
abbrev Trio (f : E →ₗ[ℂ] ℂ) (x y z : E) (d : Six) :=
  Read3 f x y z d.s d.t d.j d.r d.l d.w

def quartets (f : E →ₗ[ℂ] ℂ) (x y z : E) : Six :=
  ⟨f (x*(x*(x*x))),f (y*(x*(x*x))),f (x*(x*(x*z))),
   f (y*(x*(x*z))),f (x*(x*(z*y))),f (y*(x*(z*y)))⟩

namespace Small

variable (R : Small x y z a b m n)
include R

lemma square : z*z = 0 := by simpa using R.zz

lemma relation : z*x = y*z + m • (x*x) + n • (x*y) := by simpa using R.zx

lemma read_xzx (F : Trio f x y z d) : f (x*(z*x)) = d.xzx m n := by
  simpa [Six.xzx] using F.xzx R

lemma read_zxx (F : Trio f x y z d) : f (z*(x*x)) = d.zxx a b m n := by
  simpa [Six.zxx] using F.zxx R

lemma read_zxy (F : Trio f x y z d) : f (z*(x*y)) = d.zxy a b m n := by
  simpa [Six.zxy] using F.zxy R

lemma read_zyy (F : Trio f x y z d) : f (z*(y*y)) = d.zyy a b m n := by
  rw [R.yy,mul_add,mul_smul_comm,mul_smul_comm,map_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,read_zxy R F,read_zxx R F]
  rfl

lemma read_zyz (F : Trio f x y z d) : f (z*(y*z)) = d.zyz a b m n := by
  have he : f (z*(z*x)) = 0 := by rw [← mul_assoc,square R,zero_mul,map_zero]
  rw [relation R,mul_add,mul_add,mul_smul_comm,mul_smul_comm,map_add,map_add,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul,read_zxx R F,read_zxy R F] at he
  unfold Six.zyz
  linear_combination he

lemma read_xzz : f (x*(z*z)) = 0 := by rw [square R,mul_zero,map_zero]

lemma step_x (f : E →ₗ[ℂ] ℂ) : Trio (afterLeft f x) x y z (quartets f x y z) := by
  have he (V : E) : afterLeft f x (y*V) = f (y*(x*V)) := congrArg f (move R.comm V).symm
  exact ⟨rfl,he _,rfl,he _,rfl,he _⟩

lemma step_y (f : E →ₗ[ℂ] ℂ) :
    Trio (afterLeft f y) x y z ((quartets f x y z).step a b) := by
  have he (V : E) : afterLeft f y (y*V) = a*f (y*(x*V))+b*f (x*(x*V)) := by
    change f (y*(y*V)) = _
    rw [R.yy.step R.comm,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact ⟨rfl,he _,rfl,he _,rfl,he _⟩

lemma append_x (f : E →ₗ[ℂ] ℂ) :
    Trio (afterRight f x) x y z ((quartets f x y z).rx a b m n) := by
  have hx := step_x R f
  have hy := step_y R f
  constructor
  · change f (x*(x*x)*x) = _
    rw [mul_assoc,mul_assoc]
    rfl
  · change f (y*(x*x)*x) = _
    rw [mul_assoc,mul_assoc]
    rfl
  · change f (x*(x*z)*x) = _
    rw [mul_assoc,mul_assoc]
    exact read_xzx R hx
  · change f (y*(x*z)*x) = _
    rw [mul_assoc,mul_assoc]
    exact read_xzx R hy
  · change f (x*(z*y)*x) = _
    rw [mul_assoc,mul_assoc,← R.comm]
    exact read_zxy (f := afterLeft f x) R hx
  · change f (y*(z*y)*x) = _
    rw [mul_assoc,mul_assoc,← R.comm]
    exact read_zxy (f := afterLeft f y) R hy

lemma append_y (f : E →ₗ[ℂ] ℂ) :
    Trio (afterRight f y) x y z ((quartets f x y z).ry a b m n) := by
  have hx := step_x R f
  have hy := step_y R f
  constructor
  · change f (x*(x*x)*y) = _
    rw [mul_assoc,mul_assoc]
    exact hx.xxy R
  · change f (y*(x*x)*y) = _
    rw [mul_assoc,mul_assoc]
    exact hy.xxy R
  · change f (x*(x*z)*y) = _
    rw [mul_assoc,mul_assoc]
    exact hx.xzy
  · change f (y*(x*z)*y) = _
    rw [mul_assoc,mul_assoc]
    exact hy.xzy
  · change f (x*(z*y)*y) = _
    rw [mul_assoc,mul_assoc]
    exact read_zyy R hx
  · change f (y*(z*y)*y) = _
    rw [mul_assoc,mul_assoc]
    exact read_zyy R hy

lemma append_z (f : E →ₗ[ℂ] ℂ) :
    Trio (afterRight f z) x y z ((quartets f x y z).rz a b m n) := by
  have hx := step_x R f
  have hy := step_y R f
  constructor
  · change f (x*(x*x)*z) = _
    rw [mul_assoc,mul_assoc]
    exact hx.xxz
  · change f (y*(x*x)*z) = _
    rw [mul_assoc,mul_assoc]
    exact hy.xxz
  · change f (x*(x*z)*z) = _
    rw [mul_assoc,mul_assoc,square R,mul_zero,mul_zero,map_zero]
    rfl
  · change f (y*(x*z)*z) = _
    rw [mul_assoc,mul_assoc,square R,mul_zero,mul_zero,map_zero]
    rfl
  · change f (x*(z*y)*z) = _
    rw [mul_assoc,mul_assoc]
    exact read_zyz R hx
  · change f (y*(z*y)*z) = _
    rw [mul_assoc,mul_assoc]
    exact read_zyz R hy

lemma mix_error (f : E →ₗ[ℂ] ℂ) : (quartets f x y z).mixError a b m n = 0 := by
  rw [Six.mixError,← read_zyz R (append_x R f),← read_zyy R (append_z R f),
    ← read_zxy R (append_x R f),← read_zxy R (append_y R f)]
  have he := congrArg (fun v => f (z*(y*v))) (relation R)
  simp only [mul_add,mul_smul_comm,map_add,map_smul,smul_eq_mul] at he
  rw [move R.comm x,move R.comm y] at he
  simp only [afterRight,LinearMap.coe_mk,AddHom.coe_mk,mul_assoc]
  linear_combination he

lemma sq_error (f : E →ₗ[ℂ] ℂ) : (quartets f x y z).sqError a b m n = 0 := by
  rw [Six.sqError,← read_zyz R (append_z R f)]
  change f (z*(y*z)*z) = 0
  rw [mul_assoc,mul_assoc,square R,mul_zero,mul_zero,map_zero]

end Small

/-- The two error rows in the fixed six-coordinate order. -/
def mixedRow (a b m n : ℂ) : Qudit 6 := ![
  a^2*b*m*n - a*b^2*n^2 + a*b*m^2 - a*b*m*n - 2*a*b*n^2 - b^2*m*n -
    b^2*n^2 - 2*b*m^2 - 4*b*m*n - b*n^2 - m^2,
  a^3*m*n - a^2*b*n^2 + a^2*m^2 - a^2*m*n - 2*a^2*n^2 - a*b*n^2 - a*m^2 -
    4*a*m*n - a*n^2 - b^2*n^2 - 3*b*m*n - 2*b*n^2 - 2*m^2 - 2*m*n,
  b*(a^2*m - a*b*n - a*m - a*n - b*n - m),
  a^3*m - a^2*b*n - a^2*m - a^2*n + a*b*m - a*b*n - a*m - b^2*n - 2*b*m - b*n,
  -b*(m+n), -a*(m+n)]

def squareRow (a b m n : ℂ) : Qudit 6 := ![
  b*n*(a*m*n + a*n^2 + m^2 + 2*m*n),
  n*(a^2*m*n + a^2*n^2 + a*m^2 + 2*a*m*n + b*m*n + b*n^2 + m^2),
  a*b*m*n - b*m*n - b*n^2 - m^2,
  a^2*m*n - a*m*n - a*n^2 + b*m*n - m^2 - 2*m*n, b*n^2, a*n^2]

def Six.dot (u : Qudit 6) (d : Six) :=
  u 0*d.s + u 1*d.t + u 2*d.j + u 3*d.r + u 4*d.l + u 5*d.w

set_option maxHeartbeats 2000000 in
lemma mixed_expansion (a b m n : ℂ) (d : Six) :
    d.dot (mixedRow a b m n) = d.mixError a b m n := by
  simp [Six.dot,mixedRow,Six.mixError,Six.rx,Six.ry,Six.rz,
    Six.zyz,Six.zyy,Six.zxx,Six.zxy,Six.xzx,Six.step]
  ring

set_option maxHeartbeats 1200000 in
lemma square_expansion (a b m n : ℂ) (d : Six) :
    d.dot (squareRow a b m n) = d.sqError a b m n := by
  simp [Six.dot,squareRow,Six.sqError,Six.rz,Six.zyz,Six.zxx,Six.zxy,Six.step]
  ring

lemma quartets_dot (u : Qudit 6) (f : E →ₗ[ℂ] ℂ) :
    QBoundary.ev u (fun i => f (quarticList x y z y i)) = (quartets f x y z).dot u := by
  rw [QBoundary.ev_apply,sum_six]
  rfl

lemma Small.mixedRow_error (R : Small x y z a b m n) :
    Error (quarticList x y z y) (mixedRow a b m n) := by
  intro φ
  rw [quartets_dot,mixed_expansion,mix_error R]

lemma Small.squareRow_error (R : Small x y z a b m n) :
    Error (quarticList x y z y) (squareRow a b m n) := by
  intro φ
  rw [quartets_dot,square_expansion,sq_error R]

/-- All scalar two-by-two minors must vanish. -/
def AllMinors (a b m n : ℂ) : Prop :=
  ∀ i j, mixedRow a b m n i * squareRow a b m n j =
    mixedRow a b m n j * squareRow a b m n i

lemma residual_minors {h : TwoQuditOp 3} {e : QBranch.Frame}
    (D : MonoTable h e a b 0 1 0 0 m n 0 0) (H : Forced h) :
    AllMinors a b m n := by
  have R : Small (gen h e.a) (gen h e.b) (gen h e.c) a b m n := D.model.regular
  exact (H.one_error D.monic_four).minor (Small.mixedRow_error R) (Small.squareRow_error R)

end
end QSkew
end PU2
