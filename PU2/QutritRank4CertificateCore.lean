module

public import PU2.QutritRank4Exact8
public import PU2.QutritCert

@[expose] public section


/-!
# Exact ground-space certificates by successive last-site slicing

The data at a step are three small integer matrices. Their columns describe
the last-site coordinates of a basis in the preceding basis. The extension
matrix records the final bond only. Its entire kernel, including the case
of a zero-dimensional kernel, parametrizes the next ground space.

Both directions use the canonical open-chain space. In particular a
certificate proves the dimension, not only the existence of some words.
-/

namespace PU2
namespace QCert
open QBoundary
open scoped Matrix BigOperators ComplexOrder

abbrev Rows (m : ℕ) := Fin m → Fin 3 × Fin 3 → ℤ
abbrev Coords (b : ℕ) := Fin 3 × Fin b
abbrev Transfer (a b : ℕ) := Coords a → Fin b → ℤ

variable {m n a b c : ℕ}

def start : Transfer 1 3 := fun p i => if p.1 = i then 1 else 0

/-- The integer matrix cutting out the next degree in last-site coordinates. -/
def bond (R : Rows m) (P : Transfer a b) (r : Fin m × Fin a) (q : Coords b) : ℤ :=
  sumFin 3 fun i => R r.1 (i,q.1) * P (i,r.2) q.2

noncomputable section

def row (R : Rows m) (r : Fin m) : TwoQudit 3 := fun p => R r p

def op (R : Rows m) : TwoQuditOp 3 := sumRankOneOpQ (row R)

theorem psd (R : Rows m) : (op R).PosSemidef := posSemidef_sumRankOneOpQ _

theorem cuts (R : Rows m) (M : TwoQudit 3) :
    M ∈ opKerQ (op R) ↔ ∀ r, row R r ⬝ᵥ M = 0 := by
  have he (r : Fin m) : star (row R r) = row R r := by
    funext p
    simp [row]
  simp only [op,mem_opKerQ_sumRankOneOpQ_iff,he]

theorem row_mem (R : Rows m) (r : Fin m) : row R r ∈ rowSpaceQ (op R) := by
  rw [qutrit_row_iff_annihilates]
  exact fun M hm => (cuts R M).mp hm r

def castMat {ι κ : Type} (P : ι → κ → ℤ) : Matrix ι κ ℂ :=
  Matrix.of fun i k => (P i k : ℂ)

lemma castMat_apply {ι κ : Type} (P : ι → κ → ℤ) (i : ι) (k : κ) :
    castMat P i k = (P i k : ℂ) := rfl

lemma sum_cast {d : ℕ} (f : Fin d → ℤ) :
    (sumFin d f : ℂ) = ∑ i, (f i : ℂ) := by
  induction d with
  | zero => simp [sumFin]
  | succ d ih =>
    rw [sumFin,Int.cast_add,ih,Fin.sum_univ_castSucc]

def partVec (x : Coords b → ℂ) (j : Fin 3) : Qudit b := fun l => x (j,l)

/-- A choice of consecutive bases together with the last-slice identities. -/
def Step (h : TwoQuditOp 3) (n : ℕ) {a b : ℕ} (P : Transfer a b) : Prop :=
  ∃ (f : Qudit a ≃ₗ[ℂ] GroundSpace1DOpenQ h n)
    (g : Qudit b ≃ₗ[ℂ] GroundSpace1DOpenQ h (n+1)),
    ∀ i v, dropLast h n i (g v) = f (partVec (castMat P *ᵥ v) i)

variable {h : TwoQuditOp 3} {R : Rows m} {P : Transfer a b} {Q : Transfer b c}

theorem Step.dim (hs : Step h n P) :
    Module.finrank ℂ (GroundSpace1DOpenQ h (n+1)) = b := by
  obtain ⟨_,g,_⟩ := hs
  rw [← g.finrank_eq,Module.finrank_fin_fun]

theorem Step.dimK (hs : Step h 1 P) : Module.finrank ℂ (opKerQ h) = b := by
  rw [← finrank_groundSpace1DOpenQ_two_eq_opKerQ]
  exact hs.dim

theorem Step.ff (hs : Step h n P) (hb : 0 < b) : IsFF1DOpenQ h (n+1) :=
  (isFF1DOpenQ_iff_finrank_pos _ _).mpr (hs.dim.symm ▸ hb)

theorem Step.dies {T : Transfer a 0} (hs : Step h n T) : ¬ IsFF1DOpenQ h (n+1) := by
  rw [isFF1DOpenQ_iff_finrank_pos,hs.dim]
  exact lt_irrefl _

def zeroEquiv (h : TwoQuditOp 3) : Qudit 1 ≃ₗ[ℂ] GroundSpace1DOpenQ h 0 where
  toFun v := ⟨fun _ => v 0, fun i => Fin.elim0 i⟩
  invFun Φ := fun _ => Φ.val ![]
  left_inv v := funext fun _ => congrArg v (Subsingleton.elim _ _)
  right_inv Φ := Subtype.ext (funext fun _ => congrArg Φ.val (Subsingleton.elim _ _))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def oneEquiv (h : TwoQuditOp 3) : Qudit 3 ≃ₗ[ℂ] GroundSpace1DOpenQ h 1 where
  toFun v := ⟨fun t => v (t 0), fun _ hi => by omega⟩
  invFun Φ := fun i => Φ.val (fun _ => i)
  left_inv _ := rfl
  right_inv Φ := Subtype.ext (funext fun t =>
    congrArg Φ.val (funext fun i => congrArg t (Subsingleton.elim 0 i)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem first (h : TwoQuditOp 3) : Step h 0 start := by
  refine ⟨zeroEquiv h,oneEquiv h,?_⟩
  intro i v
  apply Subtype.ext
  funext t
  change v ((Fin.snoc (α := fun _ => Fin 3) t i) (Fin.last 0)) =
    (castMat start *ᵥ v) (i,0)
  rw [Fin.snoc_last]
  simp [Matrix.mulVec,dotProduct,castMat_apply,start]

lemma bond_apply (R : Rows m) (P : Transfer a b) (x : Coords b → ℂ)
    (r : Fin m) (k : Fin a) :
    (castMat (bond R P) *ᵥ x) (r,k) =
      ∑ p : Fin 3 × Fin 3, row R r p *
        partVec (castMat P *ᵥ partVec x p.2) p.1 k := by
  simp only [Matrix.mulVec,dotProduct,partVec,castMat_apply,bond,sum_cast,
    Int.cast_mul,Finset.sum_mul,Fintype.sum_prod_type,row,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm (f := fun i j =>
    ∑ l : Fin b, (R r (i,j) : ℂ) * ((P (i,k) l : ℂ) * x (j,l)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

/-- The extension equations in coordinates are exactly the two-site tests
on the family obtained from the current basis. -/
lemma coordinate_identity (R : Rows m) (P : Transfer a b)
    (f : Qudit a ≃ₗ[ℂ] GroundSpace1DOpenQ (op R) n)
    (g : Qudit b ≃ₗ[ℂ] GroundSpace1DOpenQ (op R) (n+1))
    (hs : ∀ i v, dropLast (op R) n i (g v) = f (partVec (castMat P *ᵥ v) i))
    (x : Coords b → ℂ) (r : Fin m) :
    f (fun k => (castMat (bond R P) *ᵥ x) (r,k)) =
      ∑ p : Fin 3 × Fin 3, row R r p •
        dropLast (op R) n p.1 (g (partVec x p.2)) := by
  simp only [hs,← map_smul,← map_sum]
  apply congrArg f
  funext k
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,bond_apply]

lemma coordinate_eval (R : Rows m) (P : Transfer a b)
    (f : Qudit a ≃ₗ[ℂ] GroundSpace1DOpenQ (op R) n)
    (g : Qudit b ≃ₗ[ℂ] GroundSpace1DOpenQ (op R) (n+1))
    (hs : ∀ i v, dropLast (op R) n i (g v) = f (partVec (castMat P *ᵥ v) i))
    (x : Coords b → ℂ) (r : Fin m) (t : Fin n → Fin 3) :
    (f (fun k => (castMat (bond R P) *ᵥ x) (r,k))).val t =
      row R r ⬝ᵥ lastPair (assemble (fun j => g (partVec x j))) t := by
  rw [coordinate_identity R P f g hs]
  simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
    Pi.smul_apply,smul_eq_mul,dotProduct,lastPair,assemble,Fin.snoc_last,Fin.init_snoc]
  rfl

lemma coordinate_iff (R : Rows m) (P : Transfer a b)
    (f : Qudit a ≃ₗ[ℂ] GroundSpace1DOpenQ (op R) n)
    (g : Qudit b ≃ₗ[ℂ] GroundSpace1DOpenQ (op R) (n+1))
    (hs : ∀ i v, dropLast (op R) n i (g v) = f (partVec (castMat P *ᵥ v) i))
    (x : Coords b → ℂ) :
    assemble (fun j => g (partVec x j)) ∈ GroundSpace1DOpenQ (op R) (n+2) ↔
      castMat (bond R P) *ᵥ x = 0 := by
  constructor
  · intro hm
    funext ⟨r,k⟩
    have he : f (fun k => (castMat (bond R P) *ᵥ x) (r,k)) = 0 := by
      apply Subtype.ext
      funext t
      rw [coordinate_eval R P f g hs]
      exact (cuts R _).mp (lastPair_mem hm t) r
    have hh := f.injective (he.trans (map_zero f).symm)
    exact congrFun hh k
  · intro he
    apply ground_of_lastPair
    · intro j
      rw [assemble_back]
      exact (g _).property
    · intro t
      rw [cuts]
      intro r
      rw [← coordinate_eval R P f g hs,he]
      change (f 0).val t = 0
      rw [map_zero]
      rfl

lemma assemble_all (g : Qudit b ≃ₗ[ℂ] GroundSpace1DOpenQ h (n+1))
    (Φ : GroundSpace1DOpenQ h (n+2)) :
    ∃ x : Coords b → ℂ, assemble (fun j => g (partVec x j)) = Φ.val := by
  refine ⟨fun p => g.symm (dropLast h (n+1) p.1 Φ) p.2,?_⟩
  change assemble (fun j => g (g.symm (dropLast h (n+1) j Φ))) = Φ.val
  simp only [LinearEquiv.apply_symm_apply]
  funext s
  change Φ.val (Fin.snoc (Fin.init s) (s (Fin.last (n+1)))) = Φ.val s
  rw [Fin.snoc_init_self]

lemma assemble_unique (g : Qudit b ≃ₗ[ℂ] GroundSpace1DOpenQ h (n+1))
    {x y : Coords b → ℂ}
    (he : assemble (fun j => g (partVec x j)) = assemble (fun j => g (partVec y j))) :
    x = y := by
  funext ⟨j,l⟩
  have hh := congrArg (fun ψ => QEnd.back ψ j) he
  simp only [assemble_back] at hh
  exact congrFun (g.injective (Subtype.ext hh)) l

def extendMap (g : Qudit b ≃ₗ[ℂ] GroundSpace1DOpenQ h (n+1)) (Q : Transfer b c)
    (hm : ∀ v, assemble (fun j => g (partVec (castMat Q *ᵥ v) j)) ∈
      GroundSpace1DOpenQ h (n+2)) :
    Qudit c →ₗ[ℂ] GroundSpace1DOpenQ h (n+2) where
  toFun v := ⟨_,hm v⟩
  map_add' u v := by
    apply Subtype.ext
    funext s
    have he (j : Fin 3) : partVec (castMat Q *ᵥ (u + v)) j =
        partVec (castMat Q *ᵥ u) j + partVec (castMat Q *ᵥ v) j := by
      rw [Matrix.mulVec_add]
      rfl
    simp only [assemble,he,map_add,Submodule.coe_add,Pi.add_apply]
  map_smul' z v := by
    apply Subtype.ext
    funext s
    have he (j : Fin 3) : partVec (castMat Q *ᵥ (z • v)) j =
        z • partVec (castMat Q *ᵥ v) j := by
      rw [Matrix.mulVec_smul]
      rfl
    simp only [assemble,he,map_smul,Submodule.coe_smul_of_tower,Pi.smul_apply,
      RingHom.id_apply]

/-- Sufficient and necessary kernel tests for one transition. -/
structure Exact (R : Rows m) (P : Transfer a b) (Q : Transfer b c) : Prop where
  kills : ∀ v, castMat (bond R P) *ᵥ (castMat Q *ᵥ v) = 0
  independent : Function.Injective (castMat Q).mulVecLin
  spans : ∀ x, castMat (bond R P) *ᵥ x = 0 → ∃ v, castMat Q *ᵥ v = x

theorem Step.extend (hs : Step (op R) n P) (he : Exact R P Q) :
    Step (op R) (n+1) Q := by
  obtain ⟨f,g,hs⟩ := hs
  have hm (v : Qudit c) : assemble (fun j => g (partVec (castMat Q *ᵥ v) j)) ∈
      GroundSpace1DOpenQ (op R) (n+2) :=
    (coordinate_iff R P f g hs _).mpr (he.kills v)
  let T := extendMap g Q hm
  have hin : Function.Injective T := by
    intro u v huv
    exact he.independent (assemble_unique g (congrArg Subtype.val huv))
  have hsurj : Function.Surjective T := by
    intro Φ
    obtain ⟨x,hx⟩ := assemble_all g Φ
    have hx' : castMat (bond R P) *ᵥ x = 0 :=
      (coordinate_iff R P f g hs _).mp (hx ▸ Φ.property)
    obtain ⟨v,rfl⟩ := he.spans x hx'
    exact ⟨v,Subtype.ext hx⟩
  refine ⟨g,LinearEquiv.ofBijective T ⟨hin,hsurj⟩,?_⟩
  intro i v
  exact assemble_drop _ (hm v) i

end
end QCert
end PU2
