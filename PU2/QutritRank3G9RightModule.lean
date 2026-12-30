module

public import PU2.QutritRank3G9Words

@[expose] public section


/-!
# Graded right modules and survival

A family of right multiplications satisfying the quadratic equations
and spanning the next space can be read backwards into ground states.
This works for constant spaces as well as for graded modules. Only the
three coordinate letters are required.
-/
namespace PU2.QR3.G9
open QBranch QBoundary QFront QWord EdgeRank QSkew
open scoped BigOperators Matrix Pointwise
noncomputable section

variable {h : TwoQuditOp 3} {a b u v w x y z t : V} {m n : ℕ}

variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [Module ℂ X] [Module ℂ Y] [Module ℂ Z]

/-- Vanishing on all right images detects a zero functional. -/
def Generates (R : Fin 3 → X →ₗ[ℂ] Y) : Prop :=
  ∀ φ : Module.Dual ℂ Y, (∀ i x, φ (R i x) = 0) → ∀ y, φ y = 0

/-- The original quadratic relations on two consecutive transitions. -/
def Bond (h : TwoQuditOp 3) (R : Fin 3 → X →ₗ[ℂ] Y) (T : Fin 3 → Y →ₗ[ℂ] Z) : Prop :=
  ∀ x M, M ∈ rowSpaceQ h → ∑ p, M p • T p.2 (R p.1 x) = 0

lemma Bond.allowed {R : Fin 3 → X →ₗ[ℂ] Y} {T : Fin 3 → Y →ₗ[ℂ] Z}
    (B : Bond h R T) (x : X) (φ : Module.Dual ℂ Z) :
    (fun p => φ (T p.2 (R p.1 x))) ∈ opKerQ h := by
  rw [mem_opKerQ_iff_forall_rowSpaceQ]
  intro M hm
  have he := congrArg φ (B x M hm)
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at he
  exact he

def follow (R : Fin 3 → X →ₗ[ℂ] Y) (L : Y →ₗ[ℂ] QState 3 (Fin n)) :
    X →ₗ[ℂ] QState 3 (Fin (n+1)) where
  toFun x s := L (R (s 0) x) (Fin.tail s)
  map_add' x y := funext fun s => by rw [map_add,map_add]; rfl
  map_smul' c x := funext fun s => by rw [map_smul,map_smul]; rfl

lemma follow_cons (R : Fin 3 → X →ₗ[ℂ] Y) (L : Y →ₗ[ℂ] QState 3 (Fin n))
    (x : X) (i : Fin 3) (s : Fin n → Fin 3) :
    follow R L x (Fin.cons i s) = L (R i x) s := by
  change L (R (Fin.cons (α := fun _ => Fin 3) i s 0) x) (Fin.tail (α := fun _ => Fin 3) (Fin.cons (α := fun _ => Fin 3) i s)) = _
  rw [Fin.cons_zero,Fin.tail_cons]

lemma Generates.follow_ne {R : Fin 3 → X →ₗ[ℂ] Y} (G : Generates R)
    {L : Y →ₗ[ℂ] QState 3 (Fin n)} (hl : L ≠ 0) : follow R L ≠ 0 := by
  intro he
  apply hl
  apply LinearMap.ext
  intro y
  funext s
  refine G ((LinearMap.proj s).comp L) ?_ y
  intro i x
  change L (R i x) s = 0
  rw [← follow_cons R,he]
  rfl

lemma Bond.follow_ground {R : Fin 3 → X →ₗ[ℂ] Y} {T : Fin 3 → Y →ₗ[ℂ] Z}
    (B : Bond h R T) (L : Z →ₗ[ℂ] QState 3 (Fin n))
    (hh : ∀ y, follow T L y ∈ GroundSpace1DOpenQ h (n+1)) (x : X) :
    follow R (follow T L) x ∈ GroundSpace1DOpenQ h (n+2) := by
  apply ground_of_firstPair
  · intro i
    have he : QEnd.front (follow R (follow T L) x) i = follow T L (R i x) :=
      funext fun _ => follow_cons _ _ _ _ _
    rw [he]
    exact hh _
  intro s
  have he : firstPair (follow R (follow T L) x) s =
      fun p => L (T p.2 (R p.1 x)) s := by
    funext p
    rw [firstPair,follow_cons,follow_cons]
  rw [he]
  exact B.allowed x ((LinearMap.proj s).comp L)

variable {E : ℕ → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]

/-- A tail of a graded right module over the quadratic algebra. -/
structure RightModule (h : TwoQuditOp 3) (E : ℕ → Type) [∀ i, AddCommGroup (E i)]
    [∀ i, Module ℂ (E i)] where
  act : ∀ i, Fin 3 → E i →ₗ[ℂ] E (i+1)
  gen : ∀ i, Generates (act i)
  bond : ∀ i, Bond h (act i) (act (i+1))
  live : ∀ i, ∃ x : E i, x ≠ 0

namespace RightModule

variable (R : RightModule h E)

theorem words (i n : ℕ) :
    ∃ L : E (i+1) →ₗ[ℂ] QState 3 (Fin n), follow (R.act i) L ≠ 0 ∧
      ∀ x, follow (R.act i) L x ∈ GroundSpace1DOpenQ h (n+1) := by
  induction n generalizing i with
  | zero =>
    obtain ⟨x,hx⟩ := R.live (i+1)
    obtain ⟨φ,hφ,_⟩ := Submodule.exists_le_ker_of_notMem
      (show x ∉ (⊥ : Submodule ℂ (E (i+1))) from hx)
    let L : E (i+1) →ₗ[ℂ] QState 3 (Fin 0) := LinearMap.pi fun _ => φ
    have hl : L ≠ 0 := by
      intro he
      exact hφ (congrFun (LinearMap.congr_fun he x) ![])
    exact ⟨L,(R.gen _).follow_ne hl,fun _ _ hj => by omega⟩
  | succ n ih =>
    obtain ⟨L,hl,hh⟩ := ih (i+1)
    exact ⟨_,(R.gen _).follow_ne hl,(R.bond i).follow_ground L hh⟩

include R in
theorem survives : ∀ n, IsFF1DOpenQ h n := by
  intro n
  obtain ⟨L,hl,hh⟩ := R.words 0 n
  apply isFF1DOpenQ_mono (Nat.le_succ n)
  by_contra he
  apply hl
  apply LinearMap.ext
  intro x
  by_contra hx
  exact he ⟨_,hx,hh x⟩

end RightModule

/-- A quadratic relation as an identity in the simultaneous word algebra. -/
lemma row_zero {M : Pair} (hm : M ∈ rowSpaceQ h) :
    ∑ p, M p • (symb h (unitV p.1) * symb h (unitV p.2)) = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]
  exact (mem_opKerQ_iff_forall_rowSpaceQ _ _).mp (gen_pair h φ) _ hm

lemma append_row (A : Word h) {M : Pair} (hm : M ∈ rowSpaceQ h) :
    ∑ p, M p • (A * symb h (unitV p.1) * symb h (unitV p.2)) = 0 := by
  have he := congrArg (A * ·) (row_zero hm)
  simpa only [Finset.mul_sum,mul_smul_comm,mul_assoc,mul_zero] using he

lemma test_product {U W : Submodule ℂ (Word h)} (he : W = U * letters h a)
    (φ : Word h →ₗ[ℂ] ℂ) (hh : ∀ i B, B ∈ U → φ (B * symb h (unitV i)) = 0) :
    W ≤ LinearMap.ker φ := by
  rw [he,Submodule.mul_le]
  intro B hb X hx
  obtain ⟨x,_,rfl⟩ := from_letters hx
  rw [LinearMap.mem_ker]
  change ((afterLeft φ B).comp (symb h)) x = 0
  rw [← evaluate_sum]
  exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (hh i B hb)

end
end PU2.QR3.G9
