module

public import PU2.QutritRank3G10OneSideB1

@[expose] public section


/-!
# Homogeneous operators for grounded suffixes

A word of length n is represented by the operator that sends a
series to the word in coordinate n, times the input constant term.
Right multiplication by a generator consumes one site on the left.
An independent last-site action commutes with these generators.
This lets us perform homogeneous eliminations inside one ring.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module QSkew
variable {E : Axes z} {A B : WAlg h}

def placeWord (h : TwoQuditOp 3) (n : ℕ) (Φ : GS h n) : Module.End ℂ (Series h) where
  toFun ψ := (ψ 0).val ![] • singleton h n Φ
  map_add' _ _ := add_smul _ _ _
  map_smul' c ψ := by
    change (c * (ψ 0).val ![]) • _ = c • _ • _
    rw [mul_smul]

def atom (h : TwoQuditOp 3) (n : ℕ) : GS h n →ₗ[ℂ] WAlg h where
  toFun Φ := MulOpposite.op (placeWord h n Φ)
  map_add' Φ Ψ := by
    apply MulOpposite.unop_injective
    apply LinearMap.ext
    intro ψ
    change (ψ 0).val ![] • singleton h n (Φ+Ψ) = (ψ 0).val ![] • singleton h n Φ +
      (ψ 0).val ![] • singleton h n Ψ
    rw [map_add,smul_add]
  map_smul' c Φ := by
    apply MulOpposite.unop_injective
    apply LinearMap.ext
    intro ψ
    change (ψ 0).val ![] • singleton h n (c • Φ) = c • (ψ 0).val ![] • singleton h n Φ
    rw [map_smul,smul_comm]

lemma atom_inj (h : TwoQuditOp 3) (n : ℕ) : Function.Injective (atom h n) := by
  rw [injective_iff_map_eq_zero]
  intro Φ hΦ
  let a : GS h 0 := ⟨fun _ => 1,fun i => Fin.elim0 i⟩
  let ψ := singleton h 0 a
  have hh : (ψ 0).val ![] = 1 := by unfold ψ; rw [singleton_at]
  have ht := LinearMap.congr_fun (congrArg MulOpposite.unop hΦ) ψ
  change (ψ 0).val ![] • singleton h n Φ = 0 at ht
  rw [hh,one_smul] at ht
  exact (singleton_at Φ).symm.trans (congrFun ht n)

lemma atom_zero (Φ : GS h n) : atom h n Φ = 0 ↔ Φ = 0 :=
  (atom_inj _ _).eq_iff' (map_zero _)

def lastOp (h : TwoQuditOp 3) (w : V) : WAlg h :=
  MulOpposite.op (show Module.End ℂ (Series h) from {
    toFun ψ := Binary.shift ψ w
    map_add' ψ ξ := funext fun i => map_add (rightCut h i w) (ψ (i+1)) (ξ (i+1))
    map_smul' c ψ := funext fun i => map_smul (rightCut h i w) c (ψ (i+1)) })

lemma gen_comm_last (h : TwoQuditOp 3) (x w : V) :
    gen h x * lastOp h w = lastOp h w * gen h x := by
  apply MulOpposite.unop_injective
  apply LinearMap.ext
  intro ψ
  exact (Binary.compat_gen _ _ ψ _).symm

lemma singleton_ne {i j : ℕ} (hij : i ≠ j) (Φ : GS h j) :
    singleton h j Φ i = 0 := Pi.single_eq_of_ne hij Φ

lemma atom_read (Φ : GS h (n+1)) (x : V) :
    atom h (n+1) Φ * gen h x = atom h n (cut h n x Φ) := by
  apply MulOpposite.unop_injective
  apply LinearMap.ext
  intro ψ
  change action h x ((ψ 0).val ![] • singleton _ _ Φ) = (ψ 0).val ![] • singleton h n (cut h n x Φ)
  rw [map_smul]
  apply congrArg ((ψ 0).val ![] • ·)
  funext i
  change cut h i x (singleton _ _ Φ (i+1)) = _
  by_cases hi : i = n
  · subst i
    rw [singleton_at,singleton_at]
  rw [singleton_ne (by omega : i+1 ≠ n+1),map_zero,singleton_ne hi]

lemma atom_tail (Φ : GS h (n+1)) (w : V) :
    atom h (n+1) Φ * lastOp h w = atom h n (rightCut h n w Φ) := by
  apply MulOpposite.unop_injective
  apply LinearMap.ext
  intro ψ
  change (lastOp h w).unop ((ψ 0).val ![] • singleton _ _ Φ) =
    (ψ 0).val ![] • singleton h n (rightCut h n w Φ)
  rw [map_smul]
  apply congrArg ((ψ 0).val ![] • ·)
  funext i
  change rightCut h i w (singleton _ _ Φ (i+1)) = _
  by_cases hi : i = n
  · subst i
    rw [singleton_at,singleton_at]
  rw [singleton_ne (by omega : i+1 ≠ n+1),map_zero,singleton_ne hi]

def Grade (h : TwoQuditOp 3) (n : ℕ) (U : WAlg h) : Prop := U ∈ LinearMap.range (atom h n)

lemma of_atom (Φ : GS h n) : Grade h n (atom h n Φ) := ⟨_,rfl⟩

namespace Grade

lemma add (ha : Grade h n A) (hb : Grade h n B) : Grade h n (A+B) :=
  (LinearMap.range (atom h n)).add_mem ha hb

lemma sub (ha : Grade h n A) (hb : Grade h n B) : Grade h n (A-B) := by
  obtain ⟨Φ,rfl⟩ := ha
  obtain ⟨Ψ,rfl⟩ := hb
  exact ⟨Φ-Ψ,map_sub (atom h n) Φ Ψ⟩

lemma smul (ha : Grade h n A) (c : ℂ) : Grade h n (c • A) :=
  (LinearMap.range (atom h n)).smul_mem c ha

lemma step (ha : Grade h (n+1) A) (x : V) : Grade h n (A*gen h x) := by
  obtain ⟨Φ,rfl⟩ := ha
  exact ⟨_,(atom_read Φ x).symm⟩

lemma last (ha : Grade h (n+1) A) (w : V) : Grade h n (A*lastOp h w) := by
  obtain ⟨Φ,rfl⟩ := ha
  exact ⟨_,(atom_tail Φ w).symm⟩

lemma detect (ha : Grade h (n+1) A) (E : Axes z) (hx : A*gen h E.x = 0)
    (hy : A*gen h E.y = 0) (hz : A*gen h z = 0) : A = 0 := by
  obtain ⟨Φ,rfl⟩ := ha
  apply (atom_zero Φ).mpr
  apply first_all
  intro v
  apply (atom_zero _).mp
  rw [← atom_read,E.expand v,map_add,map_add,map_smul,map_smul,map_smul,mul_add,mul_add,
    mul_smul_comm,mul_smul_comm,mul_smul_comm,hx,hy,hz,smul_zero,smul_zero,smul_zero,add_zero,add_zero]

lemma coeff (ha : Grade h 0 A) (hb : Grade h 0 B) (hn : B ≠ 0) :
    ∃ c : ℂ, c • B = A := by
  obtain ⟨Φ,rfl⟩ := ha
  obtain ⟨Ψ,rfl⟩ := hb
  have hh : Ψ.val ![] ≠ 0 := by
    intro he
    apply hn
    apply (atom_zero _).mpr
    apply Subtype.ext
    funext t
    rw [Subsingleton.elim t ![]]
    exact he
  refine ⟨Φ.val ![] / Ψ.val ![],?_⟩
  rw [← map_smul]
  apply congrArg (atom h 0)
  apply Subtype.ext
  funext t
  rw [Subsingleton.elim t ![]]
  exact div_mul_cancel₀ _ hh

end Grade


end
end G10
end QR3
end PU2
