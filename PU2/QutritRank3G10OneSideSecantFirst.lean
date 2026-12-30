module

public import PU2.QutritRank3G10OneSideSecantRecovery

@[expose] public section


/-!
# First tests at a chord

If the residue vanishes after W, both first tests reduce to a
fixed two by two system for the two coordinates of T. Its matrix
is invertible for every choice of the chord.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module QSkew
namespace Secant
variable {F : Type} [Ring F] [Algebra ℂ F] {X Y Z A B M N L U V T K O C R S P Q : F}
variable {d b c p q r g s l i j k : ℂ}

structure Chord (d b c p q r g s l i j : ℂ) : Prop where
  one : End d b c p q r g s l i
  two : End d b c p q r g s l j
  sep : i ≠ j

structure Rows (X Y Z U V T L R S : F) (d b c p q r : ℂ) : Prop where
  uz : U*Z = 0
  tz : T*Z = 0
  vw : V*W X Y Z d b = c • (U*X)
  vy : (S-U)*Y = V*lam X Z p q + r • (U*X)
  lw : L*W X Y Z d b = c • (T*X)
  ly : (R-T)*Y = L*lam X Z p q + r • (T*X)
  R_eq : R = p • V + q • U
  S_eq : S = d • V + b • U

def Tests (X Y Z T L R S : F) (d b c p q r g i : ℂ) :=
  TestPair X Y Z (beta d b g i • piRow R L T d b)
    (resRow R S L T d b c p q r g i) d b c p q r i

lemma Rows.from_prefix (H : Laws X Y Z d b c p q r) (hb : B*Z = 0) :
    Rows X Y Z (B*X*Z) (B*X*X) (B*Y*Z) (B*Y*X) (B*Y*Y) (B*X*Y) d b c p q r := by
  have hh := split_of H hb
  exact ⟨H.square _,H.square _,H.x_law _,H.y_law _,H.x_law _,H.y_law _,hh.y',hh.y⟩

def G (R S : F) (d b c p r g : ℂ) :=
  poleRow R S d c p r (delta d b g)
def shiftedΓ (R L T : F) (d p q c g : ℂ) :=
  gamRow R L T d p q + (c*g) • R

lemma residue (R S L T : F) (d b c p q r g i : ℂ) :
    resRow R S L T d b c p q r g i =
      beta d b g i • shiftedΓ R L T d p q c g + g • G R S d b c p r g := by
  unfold resRow shiftedΓ G poleRow beta
  module

lemma Tests.shift (ha : Tests X Y Z T L R S d b c p q r g i)
    (I : End d b c p q r g s l i) (hz : G R S d b c p r g * W X Y Z d b = 0) :
    l₀ d b p q i • (piRow R L T d b * W X Y Z d b) =
      (b*i-q) • (shiftedΓ R L T d p q c g * W X Y Z d b) := by
  have ht := TestPair.first ha
  rw [residue,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,hz,smul_zero,add_zero] at ht
  apply sub_eq_zero.mp
  apply Graded.Cubic.cancel_scale (show beta d b g i ≠ 0 from I.nz)
  linear_combination (norm := module) ht

lemma Chord.elim (H : Chord d b c p q r g s l i j)
    (h₁ : l₀ d b p q i • P = (b*i-q) • Q)
    (h₂ : l₀ d b p q j • P = (b*j-q) • Q) : P = 0 ∧ Q = 0 := by
  have ht : l₀ d b p q i * (b*j-q) - l₀ d b p q j * (b*i-q) ≠ 0 := by
    rw [l₀_eq,l₀_eq,show (d*(b*i-q)+(b-1)*(p-d*i)) * (b*j-q) -
        (d*(b*j-q)+(b-1)*(p-d*j)) * (b*i-q) =
        (b-1)*(j-i)*det d b p q by unfold det; ring]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr H.one.tilt) (sub_ne_zero.mpr H.sep.symm))
      H.one.delta_ne
  constructor
  · apply Graded.Cubic.cancel_scale ht
    linear_combination (norm := module) (b*j-q) • h₁ - (b*i-q) • h₂
  apply Graded.Cubic.cancel_scale ht
  linear_combination (norm := module) l₀ d b p q j • h₁ - l₀ d b p q i • h₂

structure Fixed (X Y Z T P : F) (d b c p q g : ℂ) : Prop where
  tz : T*Z = 0
  pi : P - d • c • (T*X) - b • (T*W X Y Z d b) = 0
  gam : d • P - p • c • (T*X) - q • (T*W X Y Z d b) + (c*g) • P = 0

lemma Rows.fixed (H : Rows X Y Z U V T L R S d b c p q r)
    (J : Chord d b c p q r g s l i j)
    (h₁ : Tests X Y Z T L R S d b c p q r g i)
    (h₂ : Tests X Y Z T L R S d b c p q r g j)
    (hz : G R S d b c p r g * W X Y Z d b = 0) :
    Fixed X Y Z T (R*W X Y Z d b) d b c p q g := by
  obtain ⟨hp,hg⟩ := J.elim (h₁.shift J.one hz) (h₂.shift J.two hz)
  simp only [shiftedΓ,piRow,gamRow,add_mul,sub_mul,smul_mul_assoc,H.lw] at hp hg
  exact ⟨H.tz,hp,hg⟩


lemma Fixed.sub {T' : F} (H : Fixed X Y Z T P d b c p q g)
    (H' : Fixed X Y Z T' P d b c p q g) :
    Fixed X Y Z (T-T') 0 d b c p q g := by
  constructor
  · rw [sub_mul,H.tz,H'.tz,sub_zero]
  · rw [sub_mul,sub_mul]
    linear_combination (norm := module) H.pi - H'.pi
  rw [sub_mul,sub_mul]
  linear_combination (norm := module) H.gam - H'.gam

lemma Fixed.vanish (H : Fixed X Y Z T 0 d b c p q g) (hc : c ≠ 0) (hd : det d b p q ≠ 0) :
    T*X = 0 ∧ T*Y = 0 := by
  unfold det at hd
  have hx : T*X = 0 := by
    apply Graded.Cubic.cancel_scale (mul_ne_zero hc hd)
    linear_combination (norm := module) q • H.pi - b • H.gam
  have hw : T*W X Y Z d b = 0 := by
    apply Graded.Cubic.cancel_scale hd
    linear_combination (norm := module) d • H.gam - p • H.pi
  rw [W,mul_sub,mul_sub,mul_smul_comm,mul_smul_comm,hx,H.tz,
    smul_zero,smul_zero,sub_zero,sub_zero] at hw
  exact ⟨hx,hw⟩

lemma Rows.left_w (H : Rows X Y Z U V T L R S d b c p q r) :
    R*W X Y Z d b = p • c • (U*X) + q • (U*W X Y Z d b) ∧
    S*W X Y Z d b = d • c • (U*X) + b • (U*W X Y Z d b) := by
  simp only [H.R_eq,H.S_eq,add_mul,smul_mul_assoc,H.vw,and_self]

lemma Rows.left_zero (H : Rows X Y Z U V T L R S d b c p q r) (hu : U = 0) :
    R*W X Y Z d b = 0 ∧ S*W X Y Z d b = 0 := by
  simpa only [hu,zero_mul,smul_zero,add_zero] using H.left_w

lemma Rows.fixed_zero (H : Rows X Y Z U V T L R S d b c p q r)
    (J : Chord d b c p q r g s l i j)
    (h₁ : Tests X Y Z T L R S d b c p q r g i)
    (h₂ : Tests X Y Z T L R S d b c p q r g j) (hu : U = 0) :
    Fixed X Y Z T 0 d b c p q g := by
  obtain ⟨hr,hs⟩ := H.left_zero hu
  rw [← hr]
  apply H.fixed J h₁ h₂
  rw [G,poleRow,add_mul,smul_mul_assoc,smul_mul_assoc,hr,hs,smul_zero,smul_zero,add_zero]

end Secant
open Module QSkew
namespace Secant
variable {E : Axes z} {A B K L T P Q R S U : WAlg h}
variable {d b c p q r g s l i j k : ℂ}
local notation "X₀" => gen h E.x
local notation "Y₀" => gen h E.y
local notation "Z₀" => gen h z

lemma Fixed.zero (H : Fixed X₀ Y₀ Z₀ T 0 d b c p q g) (hc : c ≠ 0) (hd : det d b p q ≠ 0)
    (hT : Grade h (n+1) T) : T = 0 := by
  obtain ⟨hx,hy⟩ := H.vanish hc hd
  exact hT.detect E hx hy H.tz

lemma Fixed.unique (H : Fixed X₀ Y₀ Z₀ T P d b c p q g)
    (H' : Fixed X₀ Y₀ Z₀ U P d b c p q g) (hc : c ≠ 0) (hd : det d b p q ≠ 0)
    (hT : Grade h (n+1) T) (hU : Grade h (n+1) U) : T = U :=
  sub_eq_zero.mp ((H.sub H').zero hc hd (hT.sub hU))

end Secant

end
end G10
end QR3
end PU2
