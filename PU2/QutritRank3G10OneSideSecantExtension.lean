module

public import PU2.QutritRank3G10OneSideSecantResidue

@[expose] public section


/-!
# The last plane of a six-site extension

On the last letter left and right actions coincide. The first
obstruction then kills the last W action on the whole word. The
X and Z relations recover the binary restriction on the preceding
site, without a dimension comparison for the two-site space.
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

lemma binary_w (H : Laws X Y Z d b c p q r) (hc : c ≠ 0)
    (hx : A*X*W X Y Z d b = 0) (hz : A*Z*W X Y Z d b = 0) :
    A*Z*X = 0 ∧ A*Z*Y = 0 := by
  rw [H.x_law] at hx
  have he := Graded.Cubic.cancel_scale hc hx
  rw [W,mul_sub,mul_sub,mul_smul_comm,mul_smul_comm,he,H.square,smul_zero,smul_zero,
    sub_zero,sub_zero] at hz
  exact ⟨he,hz⟩

lemma front_zero (H : Laws X Y Z d b c p q r) (hz : A*Z = 0) :
    A*X*W X Y Z d b = 0 := by
  rw [H.x_law,hz,zero_mul,smul_zero]

end Secant
open Module QSkew
namespace Secant
variable {E : Axes z} {A B K L T P Q R S U : WAlg h}
variable {d b c p q r g s l i j k : ℂ}
local notation "X₀" => gen h E.x
local notation "Y₀" => gen h E.y
local notation "Z₀" => gen h z

def wVec (E : Axes z) (d b : ℂ) := E.y - d • E.x - b • z

lemma gen_w : gen h (wVec E d b) = W X₀ Y₀ Z₀ d b := by
  rw [wVec,map_sub,map_sub,map_smul,map_smul]
  rfl

lemma suffix_read (A : WAlg h) (w x : QBranch.V) :
    A*lastOp h w*gen h x = A*gen h x*lastOp h w := by
  rw [mul_assoc,← gen_comm_last,← mul_assoc]

lemma single_action (ha : Grade h 1 A) (w : QBranch.V) : A*lastOp h w = A*gen h w := by
  obtain ⟨Φ,rfl⟩ := ha
  rw [atom_tail,atom_read,Binary.single_right]

lemma end_action (ha : Grade h 2 A) (x : QBranch.V) :
    A*lastOp h (wVec E d b)*gen h x = A*gen h x*W X₀ Y₀ Z₀ d b := by
  rw [suffix_read,single_action (ha.step x),gen_w]

lemma pair_binary (ha : Grade h 2 A) (H : Laws X₀ Y₀ Z₀ d b c p q r)
    (hc : c ≠ 0) (hw : A*lastOp h (wVec E d b) = 0) : A*Z₀ = 0 := by
  have hx := end_action (E := E) (d := d) (b := b) ha E.x
  have hz := end_action (E := E) (d := d) (b := b) ha z
  rw [hw,zero_mul] at hx hz
  obtain ⟨hu,hv⟩ := binary_w H hc hx.symm hz.symm
  exact (ha.step z).detect E hu hv (H.square _)

lemma right_mem {Φ : GS h (n+2)} (ha : Φ ∈ D h (n+2) u) (w : QBranch.V) :
    rightCut h (n+1) w Φ ∈ D h (n+1) u := by
  have he : cut h (n+1) u Φ = 0 := LinearMap.mem_ker.mp ha
  apply LinearMap.mem_ker.mpr
  rw [cuts_commute,he,map_zero]

lemma after_cut (Φ : GS h 6) (w : QBranch.V) :
    rowU (atom h 5 (rightCut h 5 w Φ)) X₀ Z₀ = rowU (atom h 6 Φ) X₀ Z₀ * lastOp h w ∧
    rowT (atom h 5 (rightCut h 5 w Φ)) X₀ Y₀ Z₀ = rowT (atom h 6 Φ) X₀ Y₀ Z₀ * lastOp h w ∧
    rowV (atom h 5 (rightCut h 5 w Φ)) X₀ Z₀ = rowV (atom h 6 Φ) X₀ Z₀ * lastOp h w := by
  simp only [← atom_tail,rowU,rowT,rowV,suffix_read,and_self]

lemma Prime.tail_kill (J : Prime d b c p q r g s l i j) (H : Laws X₀ Y₀ Z₀ d b c p q r)
    (he : tiltTest d b c p q r g i j) {Φ : GS h 6} (ha : Φ ∈ D h 6 (axis E s l)) :
    atom h 6 Φ * lastOp h (wVec E d b) = 0 := by
  let Ψ := rightCut h 5 (wVec E d b) Φ
  have hs := axis_start (right_mem ha (wVec E d b))
  have hb := ((of_atom Φ).step E.x).step z
  obtain ⟨hu,ht,_⟩ := after_cut (E := E) Φ (wVec E d b)
  have hx : rowU (atom h 5 Ψ) X₀ Z₀ * X₀ = 0 := by
    rw [hu,rowU,end_action ((hb.step E.x).step z) E.x]
    exact front_zero (A := atom h 6 Φ * X₀ * Z₀ * X₀ * Z₀) H (H.square _)
  have hy : rowT (atom h 5 Ψ) X₀ Y₀ Z₀ * X₀ = 0 := by
    rw [ht,rowT,end_action ((hb.step E.y).step z) E.x]
    exact front_zero (A := atom h 6 Φ * X₀ * Z₀ * Y₀ * Z₀) H (H.square _)
  have hy' := (sites H _).tilt he (checks H hs J.one) (checks H hs J.two) hx hy
  have hh := ((((of_atom Ψ).step E.x).step z).step E.x).step z
  rw [atom_tail]
  exact J.inject H (of_atom Ψ) hs (hh.detect E hx hy' (H.square _))

lemma Prime.binary_survivor (J : Prime d b c p q r g s l i j)
    (H : Laws X₀ Y₀ Z₀ d b c p q r)
    (he : tiltTest d b c p q r g i j) {Φ : GS h 6} (ha : Φ ∈ D h 6 (axis E s l))
    (w : QBranch.V) : rowV (atom h 5 (rightCut h 5 w Φ)) X₀ Z₀ * Z₀ = 0 := by
  have hh := J.tail_kill H he ha
  have hv : rowV (atom h 6 Φ) X₀ Z₀ * lastOp h (wVec E d b) = 0 := by
    rw [← (after_cut (E := E) _ _).2.2,← atom_tail,hh,rowV,zero_mul,zero_mul,zero_mul,zero_mul]
  have hb := ((((of_atom Φ).step E.x).step z).step E.x).step E.x
  rw [(after_cut (E := E) Φ w).2.2,suffix_read,rowV,pair_binary hb H J.one.c_ne hv,zero_mul]

end Secant


end
end G10
end QR3
end PU2
