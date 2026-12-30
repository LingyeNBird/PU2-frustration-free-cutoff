module

public import PU2.InvolutiveYangBaxterWords
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import PU2.QuadAlg
public import Mathlib.Tactic.IntervalCases

@[expose] public section


/-!
# Localizing the adjacent relations

The action on any fixed background restricts to the indicated two or
three sites. We work throughout on functions of computational words.
-/
namespace PU2.YB

open scoped Matrix

noncomputable section

variable {α β : Type} [Fintype α] [Fintype β]

def Acts (f : β → α) (A : Sq α) (B : Sq β) : Prop :=
  ∀ v : α → ℂ, (A *ᵥ v) ∘ f = B *ᵥ (v ∘ f)

namespace Acts

variable {f : β → α} {A A' : Sq α} {B B' : Sq β}

lemma mul (h : Acts f A B) (h' : Acts f A' B') : Acts f (A*A') (B*B') := by
  intro v
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,h,h']

lemma one [DecidableEq α] [DecidableEq β] : Acts f 1 1 := by
  intro v
  simp only [Matrix.one_mulVec]

lemma sum {ι : Type} (s : Finset ι) (a : ι → Sq α) (b : ι → Sq β)
    (h : ∀ i, Acts f (a i) (b i)) : Acts f (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  intro v
  rw [Matrix.sum_mulVec,Matrix.sum_mulVec]
  funext j
  simp only [Function.comp_apply,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => congrFun (h i v) j

lemma scale (h : Acts f A B) (z : ℂ) : Acts f (z • A) (z • B) := by
  intro v
  rw [Matrix.smul_mulVec,Matrix.smul_mulVec,← h]
  rfl

lemma eq_of_cover {γ : Type} (e : γ → β → α)
    (hc : ∀ x, ∃ t u, e t u = x)
    (ha : ∀ t, Acts (e t) A B) (hb : ∀ t, Acts (e t) A' B) :
    A = A' := by
  classical
  ext x y
  obtain ⟨t,u,rfl⟩ := hc x
  have he := congrFun ((ha t (Pi.single y 1)).trans (hb t (Pi.single y 1)).symm) u
  simpa [Matrix.mulVec,dotProduct,Pi.single_apply] using he

section

variable [DecidableEq α] [DecidableEq β] {S : ℕ → Sq α} {T : ℕ → Sq β}

lemma desc {k : ℕ} (h : ∀ i, i < k → Acts f (S i) (T i)) (j : ℕ) :
    Acts f (drop S k j) (drop T k j) := by
  induction k with
  | zero => exact one
  | succ k ih =>
    by_cases hj : j ≤ k
    · rw [drop_step _ hj,drop_step _ hj]
      exact (h k (by omega)).mul (ih (fun i hi => h i (by omega)))
    · simp only [drop,ite_eq_right hj]
      exact one

lemma asc (i j r : ℕ) (h : ∀ l, l < r → Acts f (S (i+l)) (T (j+l))) :
    Acts f (rise S i r) (rise T j r) := by
  induction r with
  | zero => exact one
  | succ r ih =>
    rw [rise_snoc,rise_snoc]
    exact (ih (fun l hl => h l (by omega))).mul (h r (by omega))

lemma average {k : ℕ} (h : ∀ i, i+1 < k → Acts f (S i) (T i)) :
    Acts f (avg S k) (avg T k) := by
  induction k with
  | zero => exact one
  | succ k ih =>
    rw [avg,avg]
    apply scale
    apply sum
    intro j
    exact (ih (fun i hi => h i (by omega))).mul (desc (fun i hi => h i (by omega)) j)

end

end Acts

abbrev Word (d n : ℕ) := Fin n → Fin d

variable {d n : ℕ}

def edgeMap (Y : TwoQuditOp d) (i j : Fin n) :
    Module.End ℂ (QState d (Fin n)) where
  toFun := applyTwoSiteQ Y i j
  map_add' v w := by
    funext x
    simp [applyTwoSiteQ,mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    funext x
    simp [applyTwoSiteQ,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Adjacent slots, extended by identity outside the given interval. -/
def slots (Y : TwoQuditOp d) (n i : ℕ) : Sq (Word d n) :=
  if hi : i+1 < n then LinearMap.toMatrix' (edgeMap Y ⟨i,by omega⟩ ⟨i+1,hi⟩)
  else 1

lemma slot_apply (Y : TwoQuditOp d) (i : ℕ) (hi : i+1 < n) (v : Word d n → ℂ) :
    slots Y n i *ᵥ v = applyTwoSiteQ Y ⟨i,by omega⟩ ⟨i+1,hi⟩ v := by
  rw [slots,dite_eq_left hi,← Matrix.mulVecLin_apply,LinearMap.mulVecLin_toMatrix']
  rfl

def patch (t : Word d n) (i : ℕ) (hi : i+1 < n) (p : Fin d × Fin d) : Word d n :=
  setTwoQ t ⟨i,by omega⟩ ⟨i+1,hi⟩ p.1 p.2

lemma patch_get (t : Word d n) (i : ℕ) (hi : i+1 < n) (p : Fin d × Fin d) :
    (patch t i hi p ⟨i,by omega⟩,patch t i hi p ⟨i+1,hi⟩) = p := by
  simp [patch,setTwoQ,Fin.ext_iff]

lemma patch_set (t : Word d n) (i : ℕ) (hi : i+1 < n) (p q : Fin d × Fin d) :
    patch (patch t i hi p) i hi q = patch t i hi q := by
  funext j
  simp [patch,setTwoQ]
  split_ifs <;> rfl

lemma slot_patch (Y : TwoQuditOp d) (i : ℕ) (hi : i+1 < n) (v : Word d n → ℂ)
    (t : Word d n) :
    (slots Y n i *ᵥ v) t =
    ∑ p, Y (t ⟨i,by omega⟩,t ⟨i+1,hi⟩) p * v (patch t i hi p) := by
  rw [slot_apply Y i hi]
  rfl

lemma pair_acts (Y : TwoQuditOp d) (i : ℕ) (hi : i+1 < n) (t : Word d n) :
    Acts (patch t i hi) (slots Y n i) Y := by
  intro v
  funext p
  rw [Function.comp_apply,slot_patch _ _ hi,patch_get]
  simp only [patch_set,Matrix.mulVec,dotProduct,Function.comp_apply]

lemma slot_square (Y : TwoQuditOp d) (hs : Y * Y = 1) (i : ℕ) (hi : i+1 < n) :
    slots Y n i * slots Y n i = 1 := by
  refine Acts.eq_of_cover (fun t => patch t i hi) (fun x => ⟨x,(x ⟨i,by omega⟩, x ⟨i+1,hi⟩),setTwoQ_self x ⟨i,by omega⟩ ⟨i+1,hi⟩⟩)
    (fun t => (pair_acts Y i hi t).mul (pair_acts Y i hi t)) ?_
  rw [hs]
  exact fun _ => Acts.one

lemma slot_far (Y : TwoQuditOp d) (i j : ℕ) (hij : i+1 < j) (hj : j+1 < n) :
    slots Y n i * slots Y n j = slots Y n j * slots Y n i := by
  have hi : i+1 < n := by omega
  have far1 (t : Word d n) (p) :
      (patch t i hi p ⟨j,by omega⟩,patch t i hi p ⟨j+1,hj⟩) = (t ⟨j,by omega⟩,t ⟨j+1,hj⟩) := by
    simp [patch,setTwoQ,Fin.ext_iff,show j ≠ i by omega,show j ≠ i+1 by omega,
      show j+1 ≠ i by omega]
  have far2 (t : Word d n) (p) :
      (patch t j hj p ⟨i,by omega⟩,patch t j hj p ⟨i+1,hi⟩) = (t ⟨i,by omega⟩,t ⟨i+1,hi⟩) := by
    simp [patch,setTwoQ,Fin.ext_iff,show i ≠ j by omega,show i ≠ j+1 by omega,
      show i+1 ≠ j by omega]
  have commute (t : Word d n) (p q) :
      patch (patch t i hi p) j hj q = patch (patch t j hj q) i hi p := by
    funext k
    simp only [patch,setTwoQ,Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  funext t
  change ((slots Y n i * slots Y n j) *ᵥ v) t = ((slots Y n j * slots Y n i) *ᵥ v) t
  simp only [← Matrix.mulVec_mulVec,slot_patch _ _ hi,slot_patch _ _ hj,
    far1,far2,commute,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def triple (i : ℕ) (t : Word d n) (w : Word d 3) : Word d n :=
  fun k => if k.val = i then w 0 else if k.val = i+1 then w 1 else
    if k.val = i+2 then w 2 else t k

lemma triple_cover (i : ℕ) (hi : i+2 < n) (x : Word d n) :
    ∃ t w, triple i t w = x := by
  refine ⟨x,![x ⟨i,by omega⟩,x ⟨i+1,by omega⟩,x ⟨i+2,hi⟩],?_⟩
  funext ⟨k,hk⟩
  simp only [triple]
  split_ifs with h0 h1 h2
  · subst k; rfl
  · subst k; rfl
  · subst k; rfl
  · rfl

lemma triple_acts (Y : TwoQuditOp d) (i : ℕ) (hi : i+2 < n) (t : Word d n)
    (l : ℕ) (hl : l+1 < 3) :
    Acts (triple i t) (slots Y n (i+l)) (slots Y 3 l) := by
  have hi' : i+l+1 < n := by omega
  have hlt : l < 2 := by omega
  intro v
  funext w
  rw [Function.comp_apply,slot_patch _ _ hi',slot_patch _ _ hl]
  refine Finset.sum_congr rfl fun p _ => ?_
  have he : patch (triple i t w) (i+l) hi' p = triple i t (patch w l hl p) := by
    funext k
    interval_cases l <;> simp [patch,setTwoQ,triple,Fin.ext_iff] <;>
      split_ifs <;> first | rfl | omega
  rw [he,Function.comp_apply]
  interval_cases l <;> simp [triple,show i+1+1 ≠ i by omega]

/-- The local braid relation on three sites. -/
def Braid (Y : TwoQuditOp d) : Prop :=
  slots Y 3 0 * slots Y 3 1 * slots Y 3 0 = slots Y 3 1 * slots Y 3 0 * slots Y 3 1

theorem slot_relations (Y : TwoQuditOp d) (hs : Y * Y = 1) (hb : Braid Y)
    (n : ℕ) : Relations (slots Y n) n := by
  refine ⟨slot_square Y hs,slot_far Y,?_⟩
  intro i hi
  have h0 (t : Word d n) := triple_acts Y i hi t 0 (by decide)
  have h1 (t : Word d n) := triple_acts Y i hi t 1 (by decide)
  refine Acts.eq_of_cover (triple i) (triple_cover i hi)
    (fun t => ((h0 t).mul (h1 t)).mul (h0 t)) ?_
  rw [show slots Y 3 0 * slots Y 3 1 * slots Y 3 0 = _ from hb]
  exact fun t => ((h1 t).mul (h0 t)).mul (h1 t)

end

end PU2.YB
