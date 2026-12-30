module

public import PU2.QutritRank3G10BinaryCutPlateau

@[expose] public section


/-!
# A stable space with invertible first generator

In a finite-dimensional realization having nonzero products of all
lengths, take a tail of least dimension. An eventual surjection by
the first generator makes it invertible on that tail. Restriction
preserves both defining relations.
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

def tailSpace (X Z : F) (n : ℕ) := ⨆ i : ℕ, part X Z (n+i)

lemma term_le (X Z : F) (hn : n ≤ m) : part X Z m ≤ tailSpace X Z n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact le_iSup (fun i => part X Z (n+i)) k

lemma tail_decrease (X Z : F) (n : ℕ) : tailSpace X Z (n+1) ≤ tailSpace X Z n :=
  iSup_le fun _ => term_le _ _ (by omega)

lemma tail_invariant (ht : T ∈ part X Z 1) {W : F} (hw : W ∈ tailSpace X Z n) :
    T*W ∈ tailSpace X Z n := by
  let L : F →ₗ[ℂ] F := {
    toFun := fun w => T*w
    map_add' := mul_add T
    map_smul' := fun _ _ => mul_smul_comm _ _ _ }
  have hl : tailSpace X Z n ≤ (tailSpace X Z n).comap L := by
    apply iSup_le
    intro i w hh
    exact term_le X Z (show n ≤ n+i+1 by omega) (add_start ht hh)
  exact hl hw

lemma tail_onto (H : Onto X Z T n) (hl : n ≤ m) {W : F} (hw : W ∈ tailSpace X Z (m+1)) :
    ∃ U ∈ tailSpace X Z m, T*U = W := by
  let L : F →ₗ[ℂ] F := {
    toFun := fun w => T*w
    map_add' := mul_add T
    map_smul' := fun _ _ => mul_smul_comm _ _ _ }
  have ht : tailSpace X Z (m+1) ≤ (tailSpace X Z m).map L := by
    apply iSup_le
    intro i
    rw [show m+1+i = m+i+1 by omega]
    intro w hh
    obtain ⟨u,hu,he⟩ := H.later (show n ≤ m+i by omega) w hh
    exact ⟨u,term_le X Z (by omega) hu,he⟩
  exact ht hw

theorem core [FiniteDimensional ℂ F] (H : Onto X Z X n)
    (hn : ∀ m, part X Z m ≠ ⊥) :
    ∃ S : Submodule ℂ F, S ≠ ⊥ ∧ (∀ w ∈ S, X*w ∈ S) ∧ (∀ w ∈ S, Z*w ∈ S) ∧
      ∀ w ∈ S, ∃ u ∈ S, X*u = w := by
  classical
  have hh : ∃ d, ∃ k, n ≤ k ∧ finrank ℂ (tailSpace X Z k) = d := ⟨_,n,le_rfl,rfl⟩
  obtain ⟨k,hk,he⟩ := Nat.find_spec hh
  have hl : Nat.find hh ≤ finrank ℂ (tailSpace X Z (k+1)) :=
    Nat.find_min' hh ⟨_,hk.trans (Nat.le_succ _),rfl⟩
  have ht := tail_decrease X Z k
  have hs := Submodule.eq_of_le_of_finrank_eq ht
    (le_antisymm (Submodule.finrank_mono ht) (he.le.trans hl))
  refine ⟨_,fun hb => hn k (eq_bot_iff.mpr ((term_le X Z le_rfl).trans hb.le)),
    fun _ h => tail_invariant (x_mem X Z) h,fun _ h => tail_invariant (z_mem X Z) h,?_⟩
  exact fun w hw => tail_onto H hk (by rwa [hs])

def left_action {S : Submodule ℂ F} (ht : ∀ w ∈ S, T*w ∈ S) : Module.End ℂ S where
  toFun w := ⟨_,ht _ w.property⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (mul_smul_comm _ _ _)

lemma left_apply {S : Submodule ℂ F} (ht : ∀ w ∈ S, T*w ∈ S) (w : S) :
    (left_action ht w).val = T*w.val := rfl

lemma left_unit {S : Submodule ℂ F} [FiniteDimensional ℂ S] (ht : ∀ w ∈ S, T*w ∈ S)
    (he : ∀ w ∈ S, ∃ u ∈ S, T*u = w) : IsUnit (left_action ht) := by
  have hs : Function.Surjective (left_action ht) := by
    intro w
    obtain ⟨u,hu,he⟩ := he _ w.property
    exact ⟨⟨u,hu⟩,Subtype.ext he⟩
  let e := LinearEquiv.ofBijective (left_action ht) ⟨(LinearMap.injective_iff_surjective).mpr hs,hs⟩
  exact ⟨⟨left_action ht,e.symm.toLinearMap,LinearMap.ext (fun w => e.apply_symm_apply w),
    LinearMap.ext (fun w => e.symm_apply_apply w)⟩,rfl⟩


variable {a b c d : ℂ}

/-- The final parameter is written with a minus sign as in (52). -/
structure Cubic (X Z : F) (a b c d : ℂ) : Prop where
  zz : Z*Z = 0
  zxz : Z*X*Z = a • (X*X*X) + b • (X*X*Z) + c • (X*Z*X) - d • (Z*X*X)

lemma Cubic.restrict (H : Cubic X Z a b c d) {S : Submodule ℂ F}
    (hx : ∀ w ∈ S, X*w ∈ S) (hz : ∀ w ∈ S, Z*w ∈ S) :
    Cubic (left_action hx) (left_action hz) a b c d := by
  constructor
  · apply LinearMap.ext
    intro v
    apply Subtype.ext
    change Z*(Z*v.val) = 0
    rw [← mul_assoc,H.zz,zero_mul]
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  have ht := congrArg (fun u => u*v.val) H.zxz
  simp only [add_mul,sub_mul,smul_mul_assoc,mul_assoc] at ht
  exact ht

lemma Cubic.transport (H : Cubic X Z a b c d) (R : Stall X Z T n) :
    Cubic R.leftX R.leftZ a b c d := by
  constructor
  · apply MulOpposite.unop_injective
    apply LinearMap.ext
    intro v
    obtain ⟨A,ha,he⟩ := R.lifted v
    apply Subtype.ext
    exact (R.second (z_mem _ _) (z_mem _ _) _ ha he).trans (by rw [mul_assoc,H.zz,mul_zero]; rfl)
  apply R.read_ext
  intro v A ha he
  unfold Stall.leftX Stall.leftZ
  rw [map_sub,map_add,map_add,map_smul,map_smul,map_smul,map_smul]
  simp only [R.triple _ _ _ v ha he]
  have ht := congrArg (fun u => A*u) H.zxz
  simpa only [mul_add,mul_sub,mul_smul_comm,← mul_assoc] using ht

theorem cubic_unit [FiniteDimensional ℂ F] (H : Cubic X Z a b c d)
    (ho : Onto X Z X n) (hn : ∀ m, part X Z m ≠ ⊥) :
    ∃ S : Submodule ℂ F, S ≠ ⊥ ∧ ∃ U V : Module.End ℂ S, Cubic U V a b c d ∧ IsUnit U := by
  obtain ⟨S,hS,hx,hz,he⟩ := core ho hn
  exact ⟨S,hS,_,_,H.restrict hx hz,left_unit hx he⟩

end Graded

end
end G10
end QR3
end PU2
