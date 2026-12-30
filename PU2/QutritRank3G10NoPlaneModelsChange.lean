module

public import PU2.QutritRank3G10NoPlaneModelsSplit

@[expose] public section


/-!
# Changing the binary frame and reversing a split system

The coordinate swap exchanges the two edges. Reversal interchanges
the site frames with the required reciprocal scalings. We also give
the normalization that sends the first binary source to slope one
and makes the first incoming coordinate -x + y on the binary line.
All operations leave z fixed.
-/

namespace PU2.QR3.G10NoPlane
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z : V}

variable {m n : ℂ}

def exchange (e : Axes z) : Axes z where
  b := e.a
  a := e.b
  d := e.d
  x := e.y
  y := e.x
  bx := e.ay
  by0 := e.ax
  bz := e.az
  ax := e.by0
  ay := e.bx
  az := e.bz
  dx := e.dy
  dy := e.dx
  dz := e.dz

def units (e : Axes z) (m n : ℂ) (hm : m ≠ 0) (hn : n ≠ 0) : Axes z where
  b := m⁻¹ • e.b
  a := n⁻¹ • e.a
  d := e.d
  x := m • e.x
  y := n • e.y
  bx := by
    rw [map_smul,ev_comm,map_smul,e.xb,smul_eq_mul,smul_eq_mul,mul_one,mul_inv_cancel₀ hm]
  by0 := by rw [map_smul,ev_comm,map_smul,e.yb,smul_zero,smul_zero]
  bz := by rw [ev_comm,map_smul,e.zb,smul_zero]
  ax := by rw [map_smul,ev_comm,map_smul,e.xa,smul_zero,smul_zero]
  ay := by
    rw [map_smul,ev_comm,map_smul,e.ya,smul_eq_mul,smul_eq_mul,mul_one,mul_inv_cancel₀ hn]
  az := by rw [ev_comm,map_smul,e.za,smul_zero]
  dx := by rw [map_smul,e.dx,smul_zero]
  dy := by rw [map_smul,e.dy,smul_zero]
  dz := e.dz

lemma exchange_row (e : Axes z) (a b p : V) : row (exchange e) b a p = row e a b p := by
  simp only [row,exchange,add_comm]

namespace Split
variable (A : Split h z)

def swap : Split h z where
  e := exchange A.e
  f := exchange A.f
  B := A.D
  D := A.B
  B0 := A.D0
  D0 := A.B0
  hp := A.hp
  hs := A.hs
  tab := by
    change Table h z (row (exchange A.e) A.f.y (-z) (-(A.D • A.f.x)))
      (row (exchange A.e) (-z) A.f.x (-(A.B • A.f.y)))
    rw [exchange_row,exchange_row]
    exact A.tab.swap

lemma swap_swap : A.swap.swap = A := rfl
lemma swap_a : A.swap.a = A.d := rfl
lemma swap_b : A.swap.b = A.c := rfl
lemma swap_c : A.swap.c = A.b := rfl
lemma swap_d : A.swap.d = A.a := rfl
lemma swap_p : A.swap.p = A.q := rfl
lemma swap_q : A.swap.q = A.p := rfl
lemma swap_B : A.swap.B = A.D := rfl
lemma swap_D : A.swap.D = A.B := rfl

lemma swap_delta : A.swap.delta = A.delta := by
  rw [delta,swap_a,swap_b,swap_c,swap_d,delta]
  ring

/-- The independent normalizations on the two frames are reciprocal
so both off-diagonal entries remain -z. -/
lemma scale_table (hm : m ≠ 0) (hn : n ≠ 0) :
    let e := units A.e m n hm hn
    let f := units A.f (n/m) (m/n) (div_ne_zero hn hm) (div_ne_zero hm hn)
    Table h z (row e f.x (-z) (-((n^2/m*A.B) • f.y)))
      (row e (-z) f.y (-((m^2/n*A.D) • f.x))) := by
  have he := OnlySquare.scale A.tab hn hm
  have h₁ : row (units A.e m n hm hn) ((n/m) • A.f.x) (-z)
      (-((n^2/m*A.B) • (m/n) • A.f.y)) =
      n • row A.e A.f.x (-z) (-(A.B • A.f.y)) := by
    funext v
    simp only [row,units,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,tensorVecQ,smul_eq_mul]
    field_simp
  have h₂ : row (units A.e m n hm hn) (-z) ((m/n) • A.f.y)
      (-((m^2/n*A.D) • (n/m) • A.f.x)) =
      m • row A.e (-z) A.f.y (-(A.D • A.f.x)) := by
    funext v
    simp only [row,units,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,tensorVecQ,smul_eq_mul]
    field_simp
  rw [← h₁,← h₂] at he
  exact he

def scale (m n : ℂ) (hm : m ≠ 0) (hn : n ≠ 0) : Split h z where
  e := units A.e m n hm hn
  f := units A.f (n/m) (m/n) (div_ne_zero hn hm) (div_ne_zero hm hn)
  B := n^2/m*A.B
  D := m^2/n*A.D
  B0 := mul_ne_zero (div_ne_zero (pow_ne_zero _ hn) hm) A.B0
  D0 := mul_ne_zero (div_ne_zero (pow_ne_zero _ hm) hn) A.D0
  hp := A.hp
  hs := A.hs
  tab := A.scale_table hm hn

variable (hm : m ≠ 0) (hn : n ≠ 0)

lemma scale_a : (A.scale m n hm hn).a = n/m^2*A.a := by
  change ev (m⁻¹ • A.e.b) ((n/m) • A.f.x) = _
  rw [map_smul,ev_comm,map_smul,ev_comm]
  simp only [smul_eq_mul,a]
  ring

lemma scale_b : (A.scale m n hm hn).b = A.b/m := by
  change ev (n⁻¹ • A.e.a) ((n/m) • A.f.x) = _
  rw [map_smul,ev_comm,map_smul,ev_comm]
  simp only [smul_eq_mul,b]
  field_simp

lemma scale_c : (A.scale m n hm hn).c = A.c/n := by
  change ev (m⁻¹ • A.e.b) ((m/n) • A.f.y) = _
  rw [map_smul,ev_comm,map_smul,ev_comm]
  simp only [smul_eq_mul,c]
  field_simp

lemma scale_d : (A.scale m n hm hn).d = m/n^2*A.d := by
  change ev (n⁻¹ • A.e.a) ((m/n) • A.f.y) = _
  rw [map_smul,ev_comm,map_smul,ev_comm]
  simp only [smul_eq_mul,d]
  ring

lemma scale_p : (A.scale m n hm hn).p = n/m*A.p := by
  change ev A.e.d ((n/m) • A.f.x) = _
  rw [map_smul]
  rfl

lemma scale_q : (A.scale m n hm hn).q = m/n*A.q := by
  change ev A.e.d ((m/n) • A.f.y) = _
  rw [map_smul]
  rfl

lemma scale_B : (A.scale m n hm hn).B = n^2/m*A.B := rfl
lemma scale_D : (A.scale m n hm hn).D = m^2/n*A.D := rfl

def Normal : Prop := A.a = -1 ∧ A.b = 1

def normalize (hb : A.b ≠ 0) : Split h z :=
  A.scale A.b (-(A.b^2)/A.a) hb (div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hb)) A.a0)

lemma normal (hb : A.b ≠ 0) : (A.normalize hb).Normal := by
  have ha := A.a0
  unfold Normal normalize
  rw [scale_a,scale_b,div_self hb]
  exact ⟨by field_simp,rfl⟩

include A in
lemma choose_normal : ∃ S : Split h z, S.Normal := by
  rcases A.one_cross with hb | hc
  · exact ⟨_,A.normal hb⟩
  exact ⟨_,A.swap.normal hc⟩

/-- The reversed first coordinates are x/B and y/D. -/
lemma reverse_table :
    let f := units A.e A.B⁻¹ A.D⁻¹ (inv_ne_zero A.B0) (inv_ne_zero A.D0)
    Table (revOp h) z (row A.f f.x (-z) (-((A.D/A.B) • f.y)))
      (row A.f (-z) f.y (-((A.B/A.D) • f.x))) := by
  have he := OnlySquare.scale A.tab.reverse (inv_ne_zero A.B0) (inv_ne_zero A.D0)
  have hB := A.B0
  have hD := A.D0
  have h₁ : row A.f (A.B⁻¹ • A.e.x) (-z) (-((A.D/A.B) • A.D⁻¹ • A.e.y)) =
      A.B⁻¹ • flipPair (row A.e A.f.x (-z) (-(A.B • A.f.y))) := by
    simp only [row,map_add,flip_tensor]
    funext v
    simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,tensorVecQ,smul_eq_mul]
    field_simp
    ring
  have h₂ : row A.f (-z) (A.D⁻¹ • A.e.y) (-((A.B/A.D) • A.B⁻¹ • A.e.x)) =
      A.D⁻¹ • flipPair (row A.e (-z) A.f.y (-(A.D • A.f.x))) := by
    simp only [row,map_add,flip_tensor]
    funext v
    simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,tensorVecQ,smul_eq_mul]
    field_simp
    ring
  rw [← h₁,← h₂] at he
  exact he

def reverse : Split (revOp h) z where
  e := A.f
  f := units A.e A.B⁻¹ A.D⁻¹ (inv_ne_zero A.B0) (inv_ne_zero A.D0)
  B := A.D/A.B
  D := A.B/A.D
  B0 := div_ne_zero A.D0 A.B0
  D0 := div_ne_zero A.B0 A.D0
  hp := (noPred_rev _).mpr A.hs
  hs := (noSucc_rev _).mpr A.hp
  tab := A.reverse_table


lemma invertX (u : V) : ev u A.e.x =
    (A.d*ev u A.f.x - A.b*ev u A.f.y + (A.b*A.q-A.d*A.p)*ev u z)/A.delta := by
  rw [eq_div_iff A.delta0,A.evalX,A.evalY]
  unfold delta
  ring

lemma invertY (u : V) : ev u A.e.y =
    (A.a*ev u A.f.y - A.c*ev u A.f.x + (A.c*A.p-A.a*A.q)*ev u z)/A.delta := by
  rw [eq_div_iff A.delta0,A.evalX,A.evalY]
  unfold delta
  ring

lemma reverse_a : A.reverse.a = A.d/(A.B*A.delta) := by
  change ev A.f.b (A.B⁻¹ • A.e.x) = _
  rw [map_smul,A.invertX,A.f.bx,A.f.by0,A.f.bz,smul_eq_mul]
  ring

lemma reverse_b : A.reverse.b = -A.b/(A.B*A.delta) := by
  change ev A.f.a (A.B⁻¹ • A.e.x) = _
  rw [map_smul,A.invertX,A.f.ax,A.f.ay,A.f.az,smul_eq_mul]
  ring

lemma reverse_c : A.reverse.c = -A.c/(A.D*A.delta) := by
  change ev A.f.b (A.D⁻¹ • A.e.y) = _
  rw [map_smul,A.invertY,A.f.bx,A.f.by0,A.f.bz,smul_eq_mul]
  ring

lemma reverse_d : A.reverse.d = A.a/(A.D*A.delta) := by
  change ev A.f.a (A.D⁻¹ • A.e.y) = _
  rw [map_smul,A.invertY,A.f.ax,A.f.ay,A.f.az,smul_eq_mul]
  ring

lemma reverse_p : A.reverse.p = (A.b*A.q-A.d*A.p)/(A.B*A.delta) := by
  change ev A.f.d (A.B⁻¹ • A.e.x) = _
  rw [map_smul,A.invertX,A.f.dx,A.f.dy,A.f.dz,smul_eq_mul]
  ring

lemma reverse_q : A.reverse.q = (A.c*A.p-A.a*A.q)/(A.D*A.delta) := by
  change ev A.f.d (A.D⁻¹ • A.e.y) = _
  rw [map_smul,A.invertY,A.f.dx,A.f.dy,A.f.dz,smul_eq_mul]
  ring

lemma reverse_B : A.reverse.B = A.D/A.B := rfl
lemma reverse_D : A.reverse.D = A.B/A.D := rfl

lemma reverse_delta : A.reverse.delta = 1/(A.B*A.D*A.delta) := by
  have hc := A.delta0
  have hB := A.B0
  have hD := A.D0
  rw [delta,A.reverse_a,A.reverse_b,A.reverse_c,A.reverse_d]
  field_simp
  unfold delta
  ring

lemma reverse_b0 (hb : A.b ≠ 0) : A.reverse.b ≠ 0 := by
  rw [A.reverse_b]
  exact div_ne_zero (neg_ne_zero.mpr hb) (mul_ne_zero A.B0 A.delta0)

lemma reverse_c0 (hc : A.c ≠ 0) : A.reverse.c ≠ 0 := by
  rw [A.reverse_c]
  exact div_ne_zero (neg_ne_zero.mpr hc) (mul_ne_zero A.D0 A.delta0)

lemma reverse_swap : A.reverse.swap = A.swap.reverse := rfl

/-- The affine transformation in unscaled coordinates. -/
def aff (x y : ℂ) : Bi :=
  (A.a*A.D*x + A.b*A.B*y + A.p, A.c*A.D*x + A.d*A.B*y+A.q)

lemma aff_inj {x y u v : ℂ} (he : A.aff x y = A.aff u v) : x = u ∧ y = v := by
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  dsimp only [aff] at hx hy
  constructor
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show A.delta*A.D*(x-u) = 0 from ?_)).resolve_left
      (mul_ne_zero A.delta0 A.D0)
    unfold delta
    linear_combination A.d * hx - A.b * hy
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show A.delta*A.B*(y-v) = 0 from ?_)).resolve_left
      (mul_ne_zero A.delta0 A.B0)
    unfold delta
    linear_combination A.a * hy - A.c * hx

lemma aff_X {i : Bi} (hi : i.1 ≠ 0) (hj : i.2 ≠ 0) :
    (A.aff (i.2/i.1) (i.1/i.2)).1 = A.Xw i/(i.1*i.2) := by
  dsimp only [aff,Xw]
  field_simp

lemma aff_Y {i : Bi} (hi : i.1 ≠ 0) (hj : i.2 ≠ 0) :
    (A.aff (i.2/i.1) (i.1/i.2)).2 = A.Yw i/(i.1*i.2) := by
  dsimp only [aff,Yw]
  field_simp

lemma aff_succ {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    A.aff (A.B*y/(A.D*x)) (A.D*x/(A.B*y)) = (A.Xc x y/(x*y),A.Yc x y/(x*y)) := by
  have hB := A.B0
  have hD := A.D0
  apply Prod.ext <;> dsimp only [aff,Xc,Yc] <;> field_simp

end Split

end
end PU2.QR3.G10NoPlane
