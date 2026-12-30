module

public import PU2.QutritRank3G10BothSecantChart

@[expose] public section


/-!
# A homogeneous secant calculation for the fixed target

Write a = b s − q and g = p − s, so the chord parameter is g/a.
Retaining both coordinates treats the pencil s = q = 0 directly.
The second endpoint is always zero. The elimination also permits
the endpoint factor a(i−1) − (b−1)g to vanish.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module QSkew
namespace Twin
namespace Homogeneous
variable {F : Type} [Ring F] [Algebra ℂ F] {X Y Z U V T L R S M N A B K C P Q : F}
variable {a b c p q g i j l s : ℂ}
open Secant


def scale (a b g i : ℂ) := a*(i-1)-(b-1)*g
def offset (a b g : ℂ) := a+(b-1)*g

abbrev Laws (X Y Z : F) (b c p q : ℂ) := Secant.Laws X Y Z 1 b c p q (p*c)

structure Setup (b c p q s l : ℂ) : Prop where
  p_ne : p ≠ 0
  g_ne : p-s ≠ 0
  c_ne : c ≠ 0
  l_ne : l ≠ 0

structure End (b c p q s l i : ℂ) : Prop extends Setup b c p q s l where
  root : l*i*(i-1) = c*(p-s)*i
  off : p-i ≠ 0
  minor : minors 1 b c p q (p*c) i ≠ 0

def moved (X Z A : F) (p s l i : ℂ) := -(p-s) • (A*X) - (l*(i-1)) • (A*Z)
def mid (X Z A : F) (b p q s l i : ℂ) :=
  (b*s-q) • (A*X*Z) + moved X Z A p s l i * X

lemma moved_z (H : Laws X Y Z b c p q) (A : F) (s l i : ℂ) :
    moved X Z A p s l i * Z = -(p-s) • (A*X*Z) := by
  rw [moved,sub_mul,smul_mul_assoc,smul_mul_assoc,H.square,smul_zero,sub_zero]

lemma moved_y (H : Laws X Y Z b c p q) (hs : StartsAt X Y Z A s l)
    (J : End b c p q s l i) :
    moved X Z A p s l i * Y =
      i • mid X Z A b p q s l i - (b*s-q+b*(p-s)) • (A*X*Z) := by
  have hh := H.initial hs
  have ht := congrArg (fun t : ℂ => t • (A*Z*X)) J.root
  simp only [mid,moved,sub_mul,smul_mul_assoc,H.x_row]
  linear_combination (norm := module) -(i-1) • hh + ht

structure Section (X Y Z B K : F) (a b c p q g i : ℂ) : Prop where
  laws : Laws X Y Z b c p q
  bz : B*Z = 0
  x : K*Y - K*X = b • (K*Z) + a • (B*Y) - (a+c*g) • (B*X)
  y : i • (K*Y) - p • (K*X) =
    q • (K*Z) + offset a b g • (B*Y) - (p*(a+c*g)) • (B*X)

lemma section_row (H : Laws X Y Z b c p q) (hs : StartsAt X Y Z A s l)
    (J : End b c p q s l i) :
    Section X Y Z (A*X*Z) (mid X Z A b p q s l i) (b*s-q) b c p q (p-s) i := by
  let B := A*X*Z
  let O := moved X Z A p s l i
  have hb : B*Z = 0 := H.square _
  have hz : O*Z = -(p-s) • B := moved_z H A s l i
  have hy : O*Y = i • ((b*s-q) • B + O*X) - (b*s-q+b*(p-s)) • B := moved_y H hs J
  constructor
  · exact H
  · exact hb
  · change ((b*s-q) • B + O*X)*Y - ((b*s-q) • B + O*X)*X =
      b • (((b*s-q) • B + O*X)*Z) + (b*s-q) • (B*Y) - (b*s-q+c*(p-s)) • (B*X)
    rw [add_mul,add_mul,add_mul,H.x_row,hz,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,
      smul_mul_assoc,hb]
    module
  have he := H.y_row O
  rw [hy,hz,sub_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc] at he
  change i • (((b*s-q) • B + O*X)*Y) - p • (((b*s-q) • B + O*X)*X) =
    q • (((b*s-q) • B + O*X)*Z) + offset (b*s-q) b (p-s) • (B*Y) -
    (p*(b*s-q+c*(p-s))) • (B*X)
  rw [add_mul _ _ X,add_mul _ _ Z,smul_mul_assoc,smul_mul_assoc,hb,offset]
  linear_combination (norm := module) he


def shifted (R L T : F) (a b c p q g i : ℂ) :=
  scale a b g i • gamRow R L T 1 p q + (g*c*(i-p)) • R

def TestsAt (X Y Z T L R : F) (a b c p q g i : ℂ) :=
  TestPair X Y Z (scale a b g i • piRow R L T 1 b)
    (shifted R L T a b c p q g i) 1 b c p q (p*c) i

namespace Section
variable (H : Section X Y Z B K a b c p q g i)
include H

lemma x_sec :
    (p-i) • (K*X) = ((p-i)*(a+c*g)) • (B*X) + scale a b g i • (B*Y) +
      (b*i-q) • (K*Z) := by
  unfold scale
  have h₂ := H.y
  unfold offset at h₂
  linear_combination (norm := module) i • H.x - h₂

lemma y_sec :
    (p-i) • (K*Y) = (p*a-offset a b g) • (B*Y) + det 1 b p q • (K*Z) := by
  unfold det
  linear_combination (norm := module) p • H.x - H.y

lemma pi :
    scale a b g i • piRow (B*Y*Y) (B*Y*X) (B*Y*Z) 1 b =
      l₁ 1 b c p q i • (K*Z*X) - (b*i-q) • (K*Z*Y) := by
  have hh := congrArg (fun u => u*Secant.W X Y Z 1 b) H.x_sec
  rw [smul_mul_assoc,H.laws.x_law,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,
    (split_of H.laws H.bz).pair.1,smul_zero,zero_add] at hh
  simp only [Secant.W,mul_sub,mul_smul_comm,H.laws.square,smul_zero,sub_zero] at hh
  unfold piRow l₁
  linear_combination (norm := module) -hh

lemma second :
    shifted (B*Y*Y) (B*Y*X) (B*Y*Z) a b c p q g i =
      l₂ 1 b p q (p*c) i • (K*Z*X) - l₀ 1 b p q i • (K*Z*Y) := by
  have h₁ := congrArg (fun u => u*Secant.lam X Z p q) H.x_sec
  have h₂ := congrArg (fun u => u*Y) H.y_sec
  rw [smul_mul_assoc,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,
    ← (split_of H.laws H.bz).pair.2] at h₁
  rw [smul_mul_assoc,H.laws.y_row,add_mul,smul_mul_assoc,smul_mul_assoc] at h₂
  simp only [Secant.lam,mul_add,mul_smul_comm,H.laws.square,smul_zero,add_zero] at h₁ h₂
  unfold shifted gamRow l₂ l₀
  simp only [scale,offset,det] at h₁ h₂ ⊢
  linear_combination (norm := module) h₁ - h₂

lemma tests : TestsAt X Y Z (B*Y*Z) (B*Y*X) (B*Y*Y) a b c p q g i := by
  rw [TestsAt,H.pi,H.second]
  have hh := (split_of H.laws (H.laws.square K)).pair
  constructor
  · simp only [sub_mul,smul_mul_assoc,hh.1,smul_zero]
    module
  simp only [sub_mul,smul_mul_assoc,hh.2]
  module

lemma kill_c (hm : minors 1 b c p q (p*c) i ≠ 0) (hb : B = 0) :
    K*Z*X = 0 ∧ K*Z*Y = 0 := by
  have h₁ := H.pi
  have h₂ := H.second
  simp only [hb,zero_mul,piRow,shifted,gamRow,smul_zero,sub_zero,add_zero] at h₁ h₂
  have ht : (b*i-q) * l₂ 1 b p q (p*c) i - l₁ 1 b c p q i * l₀ 1 b p q i ≠ 0 := hm
  constructor
  · apply Graded.Cubic.cancel_scale ht
    linear_combination (norm := module) l₀ 1 b p q i • h₁ - (b*i-q) • h₂
  apply Graded.Cubic.cancel_scale ht
  linear_combination (norm := module) l₂ 1 b p q (p*c) i • h₁ - l₁ 1 b c p q i • h₂

lemma kill_k (hi : p-i ≠ 0) (hb : B = 0) (hz : K*Z = 0) : K*X = 0 ∧ K*Y = 0 := by
  have h₁ := H.x_sec
  have h₂ := H.y_sec
  simp only [hb,hz,zero_mul,smul_zero,add_zero] at h₁ h₂
  exact ⟨Graded.Cubic.cancel_scale hi h₁,Graded.Cubic.cancel_scale hi h₂⟩

end Section

lemma test (H : Laws X Y Z b c p q) (hs : StartsAt X Y Z A s l) (J : End b c p q s l i) :
    TestsAt X Y Z (rowT A X Y Z) (rowL A X Y Z) (rowR A X Y Z) (b*s-q) b c p q (p-s) i :=
  (section_row H hs J).tests

lemma clear_mid (hb : A*X*Z = 0) (hk : mid X Z A b p q s l i = 0) :
    -(p-s) • (A*X*X) - (l*(i-1)) • (A*Z*X) = 0 := by
  rw [mid,hb,smul_zero,zero_add,moved,sub_mul,smul_mul_assoc,smul_mul_assoc] at hk
  exact hk

lemma clear_both (H : Laws X Y Z b c p q) (hs : StartsAt X Y Z A s l)
    (J : End b c p q s l i) (hi : i ≠ 0) (hb : A*X*Z = 0)
    (h₁ : mid X Z A b p q s l i = 0) (h₂ : mid X Z A b p q s l 0 = 0) :
    A*X*X = 0 ∧ A*X*Y = 0 ∧ A*Z*X = 0 ∧ A*Z*Y = 0 := by
  have ha := clear_mid hb h₁
  have ht := clear_mid hb h₂
  have hx : A*Z*X = 0 := by
    apply Graded.Cubic.cancel_scale (mul_ne_zero J.l_ne hi)
    linear_combination (norm := module) ht - ha
  rw [hx,smul_zero,sub_zero] at ha
  have hh := Graded.Cubic.cancel_scale (neg_ne_zero.mpr J.g_ne) ha
  have h₃ := H.x_row A
  have h₄ := H.initial hs
  simp only [hh,hb,hx,smul_zero,add_zero] at h₃ h₄
  exact ⟨hh,h₃,hx,Graded.Cubic.cancel_scale J.l_ne h₄⟩

structure Chord (b c p q s l i : ℂ) : Prop where
  moving : End b c p q s l i
  fixed : End b c p q s l 0
  sep : i ≠ 0


def slopeAt (c p s i : ℂ) := c*(p-s)/(i-1)
def den (b p q s i : ℂ) := scale (b*s-q) b (p-s) i

lemma den_zero (b p q s : ℂ) : den b p q s 0 = p + σ b p q - s := by
  unfold den scale σ
  ring

lemma fixed_minor (b c p q : ℂ) :
    minors 1 b c p q (p*c) 0 = -(p*c-q)*Twin.K b p q := by
  unfold minors det Twin.K
  ring

section Actual
variable {E : Axes z} {A : WAlg h}
local notation "X₀" => gen h E.x
local notation "Y₀" => gen h E.y
local notation "Z₀" => gen h z

lemma chord_of (D : Chart h z E b c p q) (hs : p-s ≠ 0) (hi : i ≠ 0)
    (hd : i ≠ 1) (hp : p-i ≠ 0) (hm : minors 1 b c p q (p*c) i ≠ 0) :
    Chord b c p q s (slopeAt c p s i) i := by
  have ht : Setup b c p q s (slopeAt c p s i) :=
    ⟨D.np,hs,D.nc,div_ne_zero (mul_ne_zero D.nc hs) (sub_ne_zero.mpr hd)⟩
  refine ⟨⟨ht,?_,hp,hm⟩,⟨ht,by ring,by rw [sub_zero]; exact D.np,?_⟩,hi⟩
  · rw [mul_right_comm _ i,slopeAt,div_mul_cancel₀ _ (sub_ne_zero.mpr hd)]
  rw [fixed_minor]
  exact mul_ne_zero (neg_ne_zero.mpr D.pc) D.K_ne

lemma generic_chord (D : Chart h z E b c p q) (hs : p-s ≠ 0) :
    ∀ᶠ i in Filter.cofinite, Chord b c p q s (slopeAt c p s i) i := by
  have hd : det 1 b p q ≠ 0 := by
    rw [det,one_mul]
    exact sub_ne_zero.mpr (sub_ne_zero.mp D.sig).symm
  have hp : p ≠ (1 : ℂ)*1 := by rw [one_mul]; exact D.gap
  filter_upwards [Secant.generic_ne 0,Secant.generic_ne 1,Secant.generic_ne p,
    good_minors hd hp c (p*c)] with i hi hn hp' hm
  exact chord_of D hs hi hn (sub_ne_zero.mpr hp'.symm) hm

lemma reset (ha : Grade h (n+4) A) (H : Laws X₀ Y₀ Z₀ b c p q)
    (J : End b c p q s l i) (hs : StartsAt X₀ Y₀ Z₀ A s l) (hb : A*X₀*Z₀ = 0) :
    mid X₀ Z₀ A b p q s l i = 0 := by
  have hh := section_row H hs J
  have hv : Grade h (n+3) (moved X₀ Z₀ A p s l i) :=
    ((ha.step E.x).smul _).sub ((ha.step z).smul _)
  have hk : Grade h (n+2) (mid X₀ Z₀ A b p q s l i) :=
    (((ha.step E.x).step z).smul _).add (hv.step E.x)
  obtain ⟨hx,hy⟩ := hh.kill_c J.minor hb
  have hz := (hk.step z).detect E hx hy (H.square _)
  obtain ⟨hx',hy'⟩ := hh.kill_k J.off hb hz
  exact hk.detect E hx' hy' hz

lemma recover (ha : Grade h (n+4) A) (H : Laws X₀ Y₀ Z₀ b c p q)
    (J : Chord b c p q s l i) (hs : StartsAt X₀ Y₀ Z₀ A s l)
    (hu : rowU A X₀ Z₀ = 0) (hv : rowV A X₀ Z₀ = 0)
    (ht : rowT A X₀ Y₀ Z₀ = 0) (hl : rowL A X₀ Y₀ Z₀ = 0) : A = 0 := by
  have hb := clear_rows ((ha.step E.x).step z) H (H.square _) hu hv ht hl
  obtain ⟨h₁,h₂,h₃,h₄⟩ := clear_both H hs J.moving J.sep hb
    (reset ha H J.moving hs hb) (reset ha H J.fixed hs hb)
  have hx := (ha.step E.x).detect E h₁ h₂ hb
  have hz := (ha.step z).detect E h₃ h₄ (H.square _)
  apply ha.detect E hx _ hz
  rw [hs,hx,hz,smul_zero,smul_zero,add_zero]

/-- Both admissibility tests at the actual covector, on any length. -/
lemma actual (D : Chart h z E b c p q) (J : Chord b c p q s l i)
    {Φ : GS h (n+1)} (hΦ : Φ ∈ QBoundary.D h (n+1) (axis E s l)) :
    let A := atom h (n+1) Φ
    TestsAt X₀ Y₀ Z₀ (rowT A X₀ Y₀ Z₀) (rowL A X₀ Y₀ Z₀) (rowR A X₀ Y₀ Z₀)
      (b*s-q) b c p q (p-s) i ∧
    TestsAt X₀ Y₀ Z₀ (rowT A X₀ Y₀ Z₀) (rowL A X₀ Y₀ Z₀) (rowR A X₀ Y₀ Z₀)
      (b*s-q) b c p q (p-s) 0 :=
  ⟨test D.law.laws (axis_start hΦ) J.moving,test D.law.laws (axis_start hΦ) J.fixed⟩

lemma actual_recover (D : Chart h z E b c p q) (J : Chord b c p q s l i)
    {Φ : GS h (n+4)} (hΦ : Φ ∈ QBoundary.D h (n+4) (axis E s l))
    (hu : rowU (atom h (n+4) Φ) X₀ Z₀ = 0)
    (hv : rowV (atom h (n+4) Φ) X₀ Z₀ = 0)
    (ht : rowT (atom h (n+4) Φ) X₀ Y₀ Z₀ = 0)
    (hl : rowL (atom h (n+4) Φ) X₀ Y₀ Z₀ = 0) : Φ = 0 := by
  apply (atom_zero _).mp
  exact recover (of_atom Φ) D.law.laws J (axis_start hΦ) hu hv ht hl

lemma axis_b (E : Axes z) (s l : ℂ) : ev (axis E s l) E.b = -s := by
  rw [axis_eval,E.xb,E.yb,E.zb]
  ring

lemma axis_P (E : Axes z) (p s l i : ℂ) : ev (axis E s l) (Twin.P E p i) = p-s-l*i := by
  rw [axis_eval,Twin.P,E.point_x,E.point_y,E.point_z]
  ring

lemma starts (D : Chart h z E b c p q) (hi : i ≠ 1) (s : ℂ) :
    ev (axis E s (slopeAt c p s i)) (Twin.P E p ((i-1)/c)) = 0 := by
  rw [axis_P,slopeAt]
  have hc := D.nc
  have h₁ := sub_ne_zero.mpr hi
  field_simp
  ring

lemma generic_slope (hc : c ≠ 0) (hg : p-s ≠ 0) {A : ℂ → Prop}
    (ht : ∀ᶠ l in Filter.cofinite, A l) :
    ∀ᶠ i in Filter.cofinite, A (slopeAt c p s i) := by
  have hh : Secant.Pencil (fun _ => c*(p-s)) (fun i => i-1) := by
    refine ⟨0,c*(p-s),1,-1,?_,fun _ => by ring,fun _ => by ring⟩
    rw [zero_mul,mul_one,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero hc hg)
  exact hh.lift ht

lemma through_target (D : Chart h z E b c p q) :
    ∀ᶠ i in Filter.cofinite, ev (axis E 0 (slopeAt c p 0 i)) (Twin.Q E b p q) ≠ 0 := by
  apply generic_slope (A := fun l => ev (axis E 0 l) (Twin.Q E b p q) ≠ 0) D.nc (by simpa using D.np : p-0 ≠ 0)
  have hn := generic_affine (a := -p) (b := b*p-q-p) (.inl (neg_ne_zero.mpr D.np))
  filter_upwards [hn] with l hl
  rw [axis_eval,Twin.Q,E.point_x,E.point_y,E.point_z]
  intro he
  apply hl
  linear_combination he

lemma nondegenerate (D : Chart h z E b c p q) (s : ℂ) :
    ∀ᶠ i in Filter.cofinite, den b p q s i ≠ 0 := by
  have he : b*s-q ≠ 0 ∨ -(b*s-q)-(b-1)*(p-s) ≠ 0 := by
    by_contra! hh
    have hg := hh.2
    rw [hh.1,neg_zero,zero_sub,neg_eq_zero] at hg
    have hp := sub_eq_zero.mp ((mul_eq_zero.mp hg).resolve_left (sub_ne_zero.mpr D.tilt))
    apply D.sig
    rw [σ,hp]
    exact (sub_eq_zero.mpr (sub_eq_zero.mp hh.1).symm)
  filter_upwards [generic_affine he] with i hi
  intro hh
  apply hi
  unfold den scale at hh
  linear_combination hh

end Actual

end Homogeneous
end Twin


namespace Twin.Homogeneous

lemma scale_delta (a b g i : ℂ) : scale a b g i = a*i-offset a b g := by
  unfold scale offset
  ring

lemma direction (b s p q : ℂ) : (b*s-q) + b*(p-s) = -σ b p q := by
  unfold σ
  ring

end Twin.Homogeneous

end
end G10
end QR3
end PU2
