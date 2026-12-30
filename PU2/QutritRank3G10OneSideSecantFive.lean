module

public import PU2.QutritRank3G10OneSideSecantSecond

@[expose] public section


/-!
# Injection of the five-site space into the binary plane

The prefix XZXZ always leaves a binary first letter. For a chord
with nonvanishing residue and κ nonzero the tests show this prefix
already determines the whole input.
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

structure Prime (d b c p q r g s l i j : ℂ) : Prop extends Chord d b c p q r g s l i j where
  hk : kap d c p r ≠ 0
  hv : leadV d b c p r g ≠ 0

def rowU (A X Z : F) := A*X*Z*X*Z
def rowV (A X Z : F) := A*X*Z*X*X
def rowT (A X Y Z : F) := A*X*Z*Y*Z
def rowL (A X Y Z : F) := A*X*Z*Y*X
def rowR (A X Y Z : F) := A*X*Z*Y*Y
def rowS (A X Y Z : F) := A*X*Z*X*Y

lemma sites (H : Laws X Y Z d b c p q r) (A : F) :
    Rows X Y Z (rowU A X Z) (rowV A X Z) (rowT A X Y Z) (rowL A X Y Z)
      (rowR A X Y Z) (rowS A X Y Z) d b c p q r :=
  Rows.from_prefix H (H.square _)

lemma checks (H : Laws X Y Z d b c p q r) (hs : StartsAt X Y Z A s l)
    (I : End d b c p q r g s l i) :
    Tests X Y Z (rowT A X Y Z) (rowL A X Y Z) (rowR A X Y Z) (rowS A X Y Z)
      d b c p q r g i := (section_of H hs I).tests

end Secant
open Module QSkew
namespace Secant
variable {E : Axes z} {A B K L T P Q R S U : WAlg h}
variable {d b c p q r g s l i j k : ℂ}
local notation "X₀" => gen h E.x
local notation "Y₀" => gen h E.y
local notation "Z₀" => gen h z

lemma vanish (H : Rows X₀ Y₀ Z₀ U B T L R S d b c p q r)
    (J : Prime d b c p q r g s l i j)
    (h₁ : Tests X₀ Y₀ Z₀ T L R S d b c p q r g i)
    (h₂ : Tests X₀ Y₀ Z₀ T L R S d b c p q r g j)
    (hB : Grade h (n+1) B) (hT : Grade h (n+1) T) (hL : Grade h (n+1) L)
    (hu : U = 0) : B = 0 ∧ T = 0 ∧ L = 0 := by
  have ht := (H.fixed_zero J.toChord h₁ h₂ hu).zero J.one.c_ne J.one.delta_ne hT
  obtain ⟨hy,hy'⟩ := H.invert J.toChord J.hk J.hv hu ht h₁ h₂
  obtain ⟨hw,hw',hl,hl'⟩ := H.components hu ht
  rw [hy,smul_zero] at hl hl'
  exact ⟨detect_three hB J.one.delta_ne hw hl hy,ht,detect_three hL J.one.delta_ne hw' hl' hy'⟩

lemma Prime.inject (J : Prime d b c p q r g s l i j)
    (H : Laws X₀ Y₀ Z₀ d b c p q r) (ha : Grade h (n+5) A)
    (hs : StartsAt X₀ Y₀ Z₀ A s l) (hu : rowU A X₀ Z₀ = 0) : A = 0 := by
  have hb := (ha.step E.x).step z
  obtain ⟨hv,ht,hl⟩ := vanish (sites H A) J (checks H hs J.one) (checks H hs J.two)
    ((hb.step E.x).step E.x) ((hb.step E.y).step z) ((hb.step E.y).step E.x) hu
  exact recover_rows ha H J.one J.two J.sep hs hu hv ht hl

def axis (E : Axes z) (s l : ℂ) : QBranch.V := E.y - (s • E.x + (1+l) • z)

lemma axis_start {Φ : GS h (n+1)} (ha : Φ ∈ D h (n+1) (axis E s l)) :
    StartsAt X₀ Y₀ Z₀ (atom h (n+1) Φ) s l := by
  have hv : headCut Φ (axis E s l) = 0 := LinearMap.mem_ker.mp ha
  rw [axis,map_sub,map_add,map_smul,map_smul,sub_eq_zero] at hv
  unfold StartsAt
  rw [atom_read,atom_read,atom_read,← head_val,hv,map_add,map_smul,map_smul]
  rfl

def useU (h : TwoQuditOp 3) (E : Axes z) : GS h 5 →ₗ[ℂ] GS h 1 :=
  (cut h 1 z).comp ((cut h 2 E.x).comp ((cut h 3 z).comp (cut h 4 E.x)))

lemma useU_atom (Φ : GS h 5) :
    rowU (atom h 5 Φ) X₀ Z₀ = atom h 1 (useU h E Φ) := by
  rw [rowU,atom_read,atom_read,atom_read,atom_read]
  rfl

lemma useU_range (H : Laws X₀ Y₀ Z₀ d b c p q r) (Φ : GS h 5) :
    useU h E Φ ∈ D h 1 z := by
  apply LinearMap.mem_ker.mpr
  apply (atom_zero _).mp
  rw [← atom_read,← useU_atom]
  exact (sites H _).uz

lemma Prime.bound (J : Prime d b c p q r g s l i j)
    (H : Laws X₀ Y₀ Z₀ d b c p q r) (hz : z ≠ 0) :
    finrank ℂ (D h 5 (axis E s l)) ≤ 2 := by
  let f := ((useU h E).domRestrict (D h 5 (axis E s l))).codRestrict (D h 1 z)
    (fun Φ => useU_range H Φ.val)
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro Φ hΦ
    have hu : useU h E Φ.val = 0 := congrArg Subtype.val hΦ
    apply Subtype.ext
    apply (atom_zero Φ.val).mp
    apply J.inject H (of_atom Φ.val) (axis_start Φ.property)
    rw [useU_atom,hu,map_zero]
  have ht := LinearMap.finrank_le_finrank_of_injective hf
  rw [← restrict_plane h 1 z,restrict_one,plane_dim hz] at ht
  exact ht

end Secant


end
end G10
end QR3
end PU2
