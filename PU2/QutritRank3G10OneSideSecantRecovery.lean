module

public import PU2.QutritRank3G10OneSideSecantTests

@[expose] public section


/-!
# Recovery from the common prefix in a secant

Use both endpoint changes to recover the two missing coordinates
of the original word. These steps work in every length at least four.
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
variable {E : Axes z} {A B K L T P Q R S U : WAlg h}
variable {d b c p q r g s l i j k : ℂ}
local notation "X₀" => gen h E.x
local notation "Y₀" => gen h E.y
local notation "Z₀" => gen h z

section
variable {F : Type} [Ring F] [Algebra ℂ F] {X Y Z M N : F}

lemma two_slopes (hi : i ≠ j) (h₁ : M + i • N = 0) (h₂ : M + j • N = 0) : N = 0 := by
  apply Graded.Cubic.cancel_scale (sub_ne_zero.mpr hi)
  linear_combination (norm := module) h₁ - h₂

lemma independent (hd : det d b p q ≠ 0) (hw : M * W X Y Z d b = 0)
    (hl : M * lam X Z p q = 0) (hy : M * Y = 0) : M*X = 0 ∧ M*Z = 0 := by
  rw [W,mul_sub,mul_sub,mul_smul_comm,mul_smul_comm,hy] at hw
  rw [lam,mul_add,mul_smul_comm,mul_smul_comm] at hl
  unfold det at hd
  constructor
  · apply Graded.Cubic.cancel_scale hd
    linear_combination (norm := module) q • hw + b • hl
  apply Graded.Cubic.cancel_scale hd
  linear_combination (norm := module) -p • hw - d • hl

end

lemma reset (hK : Grade h (n+2) K)
    (H : Section X₀ Y₀ Z₀ B K d b c p q r g i)
    (J : End d b c p q r g s l i) (hb : B = 0) : K = 0 := by
  obtain ⟨hx,hy⟩ := H.clear_zero J hb
  have hc := (hK.step z).detect E hx hy (H.laws.square _)
  obtain ⟨hx',hy'⟩ := H.clear_last J hb hc
  exact hK.detect E hx' hy' hc

lemma recover_step (ha : Grade h (n+4) A) (H : Laws X₀ Y₀ Z₀ d b c p q r)
    (J : End d b c p q r g s l i) (hs : StartsAt X₀ Y₀ Z₀ A s l)
    (hb : A*X₀*Z₀ = 0) :
    A*X₀*X₀ + slope d p s l i • (A*Z₀*X₀) = 0 := by
  have hO : Grade h (n+3) (changed X₀ Z₀ A g d p s l i) :=
    ((ha.step E.x).add ((ha.step z).smul _)).smul _
  have hK := ((ha.step E.x).step z).add (hO.step E.x)
  have ht := reset hK (section_of H hs J) J hb
  change A*X₀*Z₀ + changed X₀ Z₀ A g d p s l i * X₀ = 0 at ht
  rw [hb,zero_add,changed,smul_mul_assoc,add_mul,smul_mul_assoc] at ht
  exact Graded.Cubic.cancel_scale (F := WAlg h) (neg_ne_zero.mpr J.ng) ht

lemma recover (ha : Grade h (n+4) A) (H : Laws X₀ Y₀ Z₀ d b c p q r)
    (I : End d b c p q r g s l i) (J : End d b c p q r g s l j) (hi : i ≠ j)
    (hs : StartsAt X₀ Y₀ Z₀ A s l) (hb : A*X₀*Z₀ = 0) : A = 0 := by
  have h₁ := recover_step ha H I hs hb
  have h₂ := recover_step ha H J hs hb
  have hz := two_slopes (F := WAlg h) (slope_ne I.toSetup hi) h₁ h₂
  rw [hz,smul_zero,add_zero] at h₁
  have h₃ := H.x_row A
  have h₄ := H.initial hs
  simp only [h₁,hb,hz,smul_zero,add_zero] at h₃ h₄
  have hx := (ha.step E.x).detect E h₁ h₃ hb
  have ht := (ha.step z).detect E hz (Graded.Cubic.cancel_scale (F := WAlg h) I.nl h₄) (H.square A)
  apply ha.detect E hx _ ht
  rw [hs,hx,ht,smul_zero,smul_zero,add_zero]

lemma clear_rows (hb : Grade h (n+2) B) (H : Laws X₀ Y₀ Z₀ d b c p q r)
    (hz : B*Z₀ = 0) (hu : B*X₀*Z₀ = 0) (hv : B*X₀*X₀ = 0)
    (ht : B*Y₀*Z₀ = 0) (hl : B*Y₀*X₀ = 0) : B = 0 := by
  have hh := split_of H hz
  have hx := hh.y
  have hy := hh.y'
  simp only [hu,hv,smul_zero,add_zero] at hx hy
  exact hb.detect E ((hb.step E.x).detect E hv hx hu) ((hb.step E.y).detect E hl hy ht) hz

lemma recover_rows (ha : Grade h (n+4) A) (H : Laws X₀ Y₀ Z₀ d b c p q r)
    (I : End d b c p q r g s l i) (J : End d b c p q r g s l j) (hi : i ≠ j)
    (hs : StartsAt X₀ Y₀ Z₀ A s l)
    (hu : A*X₀*Z₀*X₀*Z₀ = 0) (hv : A*X₀*Z₀*X₀*X₀ = 0)
    (ht : A*X₀*Z₀*Y₀*Z₀ = 0) (hl : A*X₀*Z₀*Y₀*X₀ = 0) : A = 0 :=
  recover ha H I J hi hs
    (clear_rows ((ha.step E.x).step z) H (H.square _) hu hv ht hl)

lemma detect_three (ha : Grade h (n+1) A) (hd : det d b p q ≠ 0)
    (hw : A * W X₀ Y₀ Z₀ d b = 0) (hl : A * lam X₀ Z₀ p q = 0)
    (hy : A * Y₀ = 0) : A = 0 := by
  obtain ⟨hx,hz⟩ := independent (F := WAlg h) hd hw hl hy
  exact ha.detect E hx hy hz

end Secant


end
end G10
end QR3
end PU2
