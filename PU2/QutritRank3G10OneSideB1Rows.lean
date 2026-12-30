module

public import PU2.QutritRank3G10BinaryCutDrop

@[expose] public section


/-!
# Normal coordinates for a single binary cubic

All cubics live in the span of xxx, xxz, xzx, zxx. To check
surjectivity by x+t z at degree four, it suffices to kill the
three possible nonzero coordinates after an initial z.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module QSkew
namespace Graded
variable {F : Type} [Ring F] [Algebra ℂ F]
variable {X Z U V W T : F} {i j k : ℕ}

variable {a b c d t : ℂ}

lemma one (hu : U ∈ part X Z 1) : ∃ i j : ℂ, U = i • X + j • Z := by
  obtain ⟨A,ha,B,hb,h⟩ := split_end hu
  obtain ⟨i,rfl⟩ := scalar ha
  obtain ⟨j,rfl⟩ := scalar hb
  exact ⟨i,j,by simpa only [smul_mul_assoc,one_mul] using h⟩

lemma two (hz : Z*Z = 0) (hu : U ∈ part X Z 2) :
    ∃ i j k : ℂ, U = i • (X*X) + j • (X*Z) + k • (Z*X) := by
  obtain ⟨A,ha,B,hb,rfl⟩ := split_start hu
  obtain ⟨i,j,rfl⟩ := one ha
  obtain ⟨k,l,rfl⟩ := one hb
  exact ⟨i,j,k,by rw [mul_add,mul_add,mul_smul_comm,mul_smul_comm,mul_smul_comm,
    mul_smul_comm,hz,smul_zero,add_zero]⟩

def fourMap (A B C D : F) : (Fin 4 → ℂ) →ₗ[ℂ] F where
  toFun f := f 0 • A + f 1 • B + f 2 • C + f 3 • D
  map_add' _ _ := by simp only [Pi.add_apply,add_smul]; abel
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,smul_add,smul_smul,RingHom.id_apply]

lemma rank_four {S : Submodule ℂ F} {A B C D : F}
    (he : ∀ U ∈ S, ∃ i j k l : ℂ, U = i • A + j • B + k • C + l • D) :
    finrank ℂ S ≤ 4 := by
  have hl : S ≤ LinearMap.range (fourMap A B C D) := by
    intro U hu
    obtain ⟨i,j,k,l,hh⟩ := he U hu
    exact ⟨![i,j,k,l],hh.symm⟩
  exact (Submodule.finrank_mono hl).trans ((LinearMap.finrank_range_le _).trans
    (finrank_fin_fun ℂ).le)

lemma rank_three {S : Submodule ℂ F} {A B C : F}
    (he : ∀ U ∈ S, ∃ i j k : ℂ, U = i • A + j • B + k • C) :
    finrank ℂ S ≤ 3 := by
  let L : (Fin 3 → ℂ) →ₗ[ℂ] F := {
    toFun := fun f => f 0 • A + f 1 • B + f 2 • C
    map_add' := by intros; simp only [Pi.add_apply,add_smul]; abel
    map_smul' := by intros; simp only [Pi.smul_apply,smul_eq_mul,smul_add,smul_smul,RingHom.id_apply] }
  have hl : S ≤ LinearMap.range L := by
    intro U hu
    obtain ⟨i,j,k,hh⟩ := he U hu
    exact ⟨![i,j,k],hh.symm⟩
  exact (Submodule.finrank_mono hl).trans ((LinearMap.finrank_range_le _).trans
    (finrank_fin_fun ℂ).le)

lemma triple_mem (hu : U ∈ part X Z 1) (hv : V ∈ part X Z 1)
    (hw : W ∈ part X Z 1) : U*V*W ∈ part X Z 3 := product (product hu hv) hw

lemma test_onto (ht : ∀ {G : Type} [AddCommGroup G] [Module ℂ G] (f : F →ₗ[ℂ] G),
    (∀ A ∈ part X Z n, f (T*A) = 0) → ∀ B ∈ part X Z (n+1), f B = 0) : Onto X Z T n := by
  let L : F →ₗ[ℂ] F := {
    toFun := fun w => T*w
    map_add' := mul_add T
    map_smul' := fun _ _ => mul_smul_comm _ _ _ }
  let S := (part X Z n).map L
  intro B hb
  have he := ht S.mkQ (fun A ha => (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,ha,rfl⟩) B hb
  exact (Submodule.Quotient.mk_eq_zero S).mp he

namespace Cubic
variable (H : Cubic X Z a b c d)
include H

lemma three (U : F) (hu : U ∈ part X Z 3) :
    ∃ i j k l : ℂ, U = i • (X*X*X) + j • (X*X*Z) + k • (X*Z*X) + l • (Z*X*X) := by
  obtain ⟨A,ha,B,hb,rfl⟩ := split_start hu
  obtain ⟨i,j,k,rfl⟩ := two H.zz ha
  obtain ⟨u,v,w,rfl⟩ := two H.zz hb
  refine ⟨i+v*a,j+v*b,k+v*c,u-v*d,?_⟩
  simp only [mul_add,mul_smul_comm,← mul_assoc,H.zz,zero_mul,smul_zero,H.zxz]
  module

lemma rank4 : finrank ℂ (part X Z 3) ≤ 4 := rank_four H.three


theorem four_test (t : ℂ)
    (ht : ∀ {G : Type} [AddCommGroup G] [Module ℂ G] (f : F →ₗ[ℂ] G),
      (∀ A ∈ part X Z 3, f (X*A) = -(t • f (Z*A))) →
      f (Z*X*X*X) = 0 ∧ f (Z*X*X*Z) = 0 ∧ f (Z*X*Z*X) = 0) :
    Onto X Z (X + t • Z) 3 := by
  apply test_onto
  intro G _ _ f hf B hb
  have he (A : F) (ha : A ∈ part X Z 3) : f (X*A) = -(t • f (Z*A)) := by
    have hh := hf A ha
    rw [add_mul,smul_mul_assoc,map_add,map_smul,add_eq_zero_iff_eq_neg] at hh
    exact hh
  obtain ⟨h₁,h₂,h₃⟩ := ht f he
  have hz (A : F) (ha : A ∈ part X Z 3) : f (Z*A) = 0 := by
    obtain ⟨i,j,k,l,rfl⟩ := H.three _ ha
    simp only [mul_add,mul_smul_comm,← mul_assoc,H.zz,zero_mul,map_add,map_smul,h₁,h₂,h₃,
      smul_zero,add_zero]
  obtain ⟨A,hA,C,hC,rfl⟩ := split_start hb
  rw [map_add,he A hA,hz A hA,hz C hC,smul_zero,neg_zero,add_zero]

end Cubic
end Graded

end
end G10
end QR3
end PU2
