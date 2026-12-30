module

public import PU2.QutritRank3G10OneSideSecantExtension

@[expose] public section


/-!
# Eliminating extensions at a good secant

The final scalar test is injective on the last contractions of any
six-site state. A one-dimensional space of such contractions would
force a product path. The initial plane avoids its possible starts.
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

def scalarWord (X Y Z : F) (d b c p r g : ℂ) :=
  G (rowR 1 X Y Z) (rowS 1 X Y Z) d b c p r g * W X Y Z d b

lemma scalarWord_eval (X Y Z A : F) (d b c p r g : ℂ) :
    A * scalarWord X Y Z d b c p r g =
      G (rowR A X Y Z) (rowS A X Y Z) d b c p r g * W X Y Z d b := by
  simp only [scalarWord,G,poleRow,rowR,rowS,one_mul,mul_add,mul_smul_comm,← mul_assoc]

end Secant
open Module QSkew
namespace Secant
variable {E : Axes z} {A B K L T P Q R S U : WAlg h}
variable {d b c p q r g s l i j k : ℂ}
local notation "X₀" => gen h E.x
local notation "Y₀" => gen h E.y
local notation "Z₀" => gen h z

def weight (h : TwoQuditOp 3) (E : Axes z) (d b c p r g : ℂ) : GS h 5 →ₗ[ℂ] WAlg h where
  toFun Φ := atom h 5 Φ * scalarWord (gen h E.x) (gen h E.y) (gen h z) d b c p r g
  map_add' _ _ := by rw [map_add,add_mul]
  map_smul' _ _ := by rw [map_smul,smul_mul_assoc]; rfl

lemma weight_grade (Φ : GS h 5) : Grade h 0 (weight h E d b c p r g Φ) := by
  have hh := (((of_atom Φ).step E.x).step z)
  have hr : Grade h 1 (rowR (atom h 5 Φ) X₀ Y₀ Z₀) := (hh.step E.y).step E.y
  have hs : Grade h 1 (rowS (atom h 5 Φ) X₀ Y₀ Z₀) := (hh.step E.x).step E.y
  change Grade h 0 (atom h 5 Φ * scalarWord X₀ Y₀ Z₀ d b c p r g)
  rw [scalarWord_eval,← gen_w]
  exact ((hr.smul _).add (hs.smul _)).step _

lemma thin_of_test {I : Submodule ℂ (GS h n)} (f : GS h n →ₗ[ℂ] WAlg h)
    (hg : ∀ Φ, Grade h 0 (f Φ)) (hf : ∀ Φ ∈ I, f Φ = 0 → Φ = 0) :
    finrank ℂ I ≤ 1 := by
  by_cases he : I = ⊥
  · rw [he,finrank_bot]; decide
  obtain ⟨Ψ,hΨ,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  have hne' : f Ψ ≠ 0 := fun h₀ => hne (hf _ hΨ h₀)
  have hs : I ≤ Submodule.span ℂ {Ψ} := by
    intro Φ hΦ
    obtain ⟨a,ha⟩ := (hg Φ).coeff (hg Ψ) hne'
    have ht := hf _ (I.sub_mem (I.smul_mem a hΨ) hΦ)
      (by rw [map_sub,map_smul,ha]; exact sub_self (f Φ))
    exact Submodule.mem_span_singleton.mpr ⟨a,sub_eq_zero.mp ht⟩
  exact (Submodule.finrank_mono hs).trans (finrank_span_singleton hne).le

lemma Prime.final_rank (J : Prime d b c p q r g s l i j)
    (H : Laws X₀ Y₀ Z₀ d b c p q r) (he : tiltTest d b c p q r g i j)
    (hu : leadU d b c p q r g ≠ 0) (D₀ : Response d b c p q r g) (ht : D₀.test i j)
    {Φ : GS h 6} (ha : Φ ∈ D h 6 (axis E s l)) : finrank ℂ (backs Φ) ≤ 1 := by
  apply thin_of_test (weight h E d b c p r g) weight_grade
  rintro _ ⟨w,rfl⟩ h₀
  let Ψ := rightCut h 5 w Φ
  change atom h 5 Ψ * scalarWord X₀ Y₀ Z₀ d b c p r g = 0 at h₀
  rw [scalarWord_eval] at h₀
  have hs := axis_start (right_mem ha w)
  obtain ⟨hx,hy⟩ := (sites H (atom h 5 Ψ)).block D₀ J.toChord hu
    (J.binary_survivor H he ha w) h₀ (checks H hs J.one) (checks H hs J.two) ht
  have hh := ((((of_atom Ψ).step E.x).step z).step E.x).step z
  apply (atom_zero Ψ).mp
  exact J.inject H (of_atom Ψ) hs (hh.detect E hx hy (sites H (atom h 5 Ψ)).uz)

def misses (h : TwoQuditOp 3) (u : QBranch.V) : Prop :=
  ∀ v, v ≠ 0 → Zone h v → ev u v ≠ 0

lemma avoids_path (hp : NoPred h) (hm : misses h u) {Φ : GS h 6}
    (ha : Φ ∈ D h 6 u) (hd : finrank ℂ (backs Φ) ≤ 1) : Φ = 0 := by
  by_contra hn
  obtain ⟨a,ha'⟩ := exists_nonzero_config (show Φ.val ≠ 0 from fun he => hn (Subtype.ext he))
  rw [tail_rank] at hd
  let P := pathOfSplit hp Φ.property ha' hd
  have hh : Rail h (P.v 0) (P.v 1) (P.v 2) (P.v 3) :=
    ⟨P.nz _,P.nz _,P.nz _,P.nz _,P.edge 0 (by decide),P.edge 1 (by decide),P.edge 2 (by decide)⟩
  exact hm _ (P.nz 0) hh.far (site_zero_mem ha a)

lemma Prime.six (J : Prime d b c p q r g s l i j)
    (H : Laws X₀ Y₀ Z₀ d b c p q r) (he : tiltTest d b c p q r g i j)
    (hu : leadU d b c p q r g ≠ 0) (D₀ : Response d b c p q r g) (ht : D₀.test i j)
    (hp : NoPred h) (hm : misses h (axis E s l)) :
    D h 6 (axis E s l) = ⊥ := by
  apply eq_bot_iff.mpr
  intro Φ hΦ
  exact (avoids_path hp hm hΦ (J.final_rank H he hu D₀ ht hΦ))

end Secant


end
end G10
end QR3
end PU2
