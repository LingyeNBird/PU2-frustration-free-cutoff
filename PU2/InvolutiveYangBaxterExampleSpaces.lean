module

public import PU2.InvolutiveYangBaxterNewton
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FinCases

@[expose] public section


/-!
# A Hermitian involution with last live degree four in dimension three

The signed swaps give five independent equations on pairs. Solving them
on triples and then overlapping triples leaves a single four-site state.
-/
namespace PU2.YB

open scoped Matrix ComplexOrder

noncomputable section

section
variable {d : ℕ} {Y : TwoQuditOp d}

/-- Orthogonal projector when Y is a Hermitian involution. -/
def proj (Y : TwoQuditOp d) := (2:ℂ)⁻¹ • (1 - Y)

lemma proj_ker (Y : TwoQuditOp d) : opKerQ (proj Y) = opKerQ (Y - 1) := by
  ext v
  change proj Y *ᵥ v = 0 ↔ (Y-1) *ᵥ v = 0
  rw [proj,Matrix.smul_mulVec,← neg_sub Y,Matrix.neg_mulVec]
  simp

lemma proj_psd (hs : Y * Y = 1) (he : Y.IsHermitian) : (proj Y).PosSemidef := by
  have ha : (proj Y)ᴴ = proj Y := by
    simp [proj,Matrix.conjTranspose_smul,he.eq]
  have hi : proj Y * proj Y = proj Y := by
    unfold proj
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,sub_mul,mul_sub,one_mul,one_mul,
      mul_sub,mul_one,hs]
    module
  have hp := Matrix.posSemidef_conjTranspose_mul_self (proj Y)
  rwa [ha,hi] at hp

end

namespace Example

abbrev D := Fin 3
abbrev Pair := D × D

def perm : Pair → Pair :=
  fun p => (![![(0,0),(0,1),(2,0)],![(1,0),(1,2),(1,1)],![(0,2),(2,1),(2,2)]] :
    D → D → Pair) p.1 p.2

def sign (p : Pair) : ℂ := if p = (1,0) ∨ p = (2,1) then 1 else -1

def Y : TwoQuditOp 3 := Matrix.of fun p q => if q = perm p then sign p else 0

def h := proj Y

lemma act (v : TwoQudit 3) (p : Pair) : (Y *ᵥ v) p = sign p * v (perm p) := by
  simp [Y,Matrix.mulVec,dotProduct]

lemma perm_perm (p : Pair) : perm (perm p) = p := by
  revert p; decide

lemma signs (p : Pair) : sign (perm p) = sign p := by
  have hs : ∀ x : Pair, (perm x = (1,0) ∨ perm x = (2,1)) ↔
      (x = (1,0) ∨ x = (2,1)) := by decide
  simp only [sign,hs]

theorem hermitian : Y.IsHermitian := by
  apply Matrix.ext
  intro i j
  have he : i = perm j ↔ j = perm i :=
    ⟨fun h => by rw [h,perm_perm],fun h => by rw [h,perm_perm]⟩
  simp only [Matrix.conjTranspose_apply,Y,Matrix.of_apply,he]
  by_cases hh : j = perm i
  · subst j; simp [signs,show star (sign i) = sign i by simp [sign]]
  · simp [hh]

theorem square : Y * Y = 1 := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  change (Y*Y) *ᵥ v = (1 : TwoQuditOp 3) *ᵥ v
  rw [← Matrix.mulVec_mulVec,Matrix.one_mulVec]
  funext p
  rw [act,act,perm_perm,signs]
  simp only [sign];split <;> simp

def Good (v : D → D → ℂ) : Prop :=
  v 0 0 = 0 ∧ v 0 1 = 0 ∧ v 2 2 = 0 ∧ v 2 0 = -v 0 2 ∧ v 1 2 = -v 1 1

lemma mem (v : TwoQudit 3) :
    v ∈ opKerQ h ↔ Good (fun i j => v (i,j)) := by
  rw [h,proj_ker]
  change (Y-1) *ᵥ v = 0 ↔ _
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero]
  constructor
  · intro hv
    have he (i j : D) := (act v (i,j)).symm.trans (congrFun hv (i,j))
    have h0 := he 0 0
    have h1 := he 0 1
    have h2 := he 2 2
    have h3 := he 2 0
    have h4 := he 1 2
    simp [sign,perm] at h0 h1 h2 h3 h4
    exact ⟨by linear_combination -h0/2,by linear_combination -h1/2,
      by linear_combination -h2/2,h3.symm,h4.symm⟩
  · rintro ⟨h0,h1,h2,h3,h4⟩
    funext ⟨i,j⟩
    rw [act]
    fin_cases i <;> fin_cases j <;> simp [sign,perm,h0,h1,h2,h3,h4]

def table (x : Fin 4 → ℂ) : D → D → ℂ :=
  ![![0,0,x 0],![x 1,x 2,-x 2],![-x 0,x 3,0]]

lemma canonical (v : D → D → ℂ) (hv : Good v) :
    v = table ![v 0 2,v 1 0,v 1 1,v 2 1] := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hv
  funext i j
  fin_cases i <;> fin_cases j <;> simp [table,h0,h1,h2,h3,h4]

def G3 (v : D → D → D → ℂ) : Prop :=
  (∀ c, Good (fun a b => v a b c)) ∧ (∀ a, Good (v a))

def tri (x : Fin 3 → ℂ) : D → D → D → ℂ :=
  ![![![0,0,0],![0,0,0],![0,0,0]],![![0,0,x 0],![x 0,0,0],![-x 0,0,0]],
    ![![0,0,0],![x 1,x 2,-x 2],![0,0,0]]]

lemma tri_good (x : Fin 3 → ℂ) : G3 (tri x) := by
  constructor <;> intro i <;> fin_cases i <;> simp [tri,Good]

lemma canonical3 (v : D → D → D → ℂ) (hv : G3 v) :
    v = tri ![v 1 0 2,v 2 1 0,v 2 1 1] := by
  have he (a b c : D) : v a b c = table ![v 0 2 c,v 1 0 c,v 1 1 c,v 2 1 c] a b :=
    congrFun (congrFun (canonical _ (hv.1 c)) a) b
  have h0 (c) : v 0 2 c = 0 := by
    fin_cases c
    · exact neg_eq_zero.mp ((hv.1 0).2.2.2.1.symm.trans (hv.2 2).1)
    · exact neg_eq_zero.mp ((hv.1 1).2.2.2.1.symm.trans (hv.2 2).2.1)
    · exact (hv.2 0).2.2.1
  have h1 : v 1 1 0 = v 1 0 2 :=
    neg_injective (((hv.1 0).2.2.2.2).symm.trans (hv.2 1).2.2.2.1)
  have h2 : v 1 1 2 = 0 := neg_eq_zero.mp
    ((hv.1 2).2.2.2.2.symm.trans (hv.2 1).2.2.1)
  have h3 : v 1 1 1 = 0 := neg_eq_zero.mp ((hv.2 1).2.2.2.2.symm.trans h2)
  funext a b c
  rw [he a b c]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [table,tri,h0,h1,h2,h3,(hv.2 1).1,(hv.2 1).2.1,(hv.2 2).2.2.2.2]

def G4 (v : D → D → D → D → ℂ) : Prop :=
  (∀ d, G3 (fun a b c => v a b c d)) ∧ (∀ a, G3 (v a))

def four (x : ℂ) : D → D → D → D → ℂ :=
  ![tri 0,tri 0,tri ![x,0,0]]

lemma four_good (x : ℂ) : G4 (four x) := by
  constructor
  · intro d
    have he : (fun a b c => four x a b c d) =
        tri ![0,(![0,0,x] : D → ℂ) d,(![x,0,0] : D → ℂ) d] := by
      funext a b c
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [four,tri]
    rw [he]
    exact tri_good _
  · intro a
    fin_cases a
    · exact tri_good 0
    · exact tri_good 0
    · exact tri_good ![x,0,0]

lemma canonical4 (v : D → D → D → D → ℂ) (hv : G4 v) :
    v = four (v 2 1 0 2) := by
  have he (a b c d : D) : v a b c d =
      tri ![v 1 0 2 d,v 2 1 0 d,v 2 1 1 d] a b c :=
    congrFun (congrFun (congrFun (canonical3 _ (hv.1 d)) a) b) c
  have hz (a : D) : v a 1 0 2 = (if a = 2 then v 2 1 0 2 else 0) := by
    fin_cases a <;> rw [he] <;> simp [tri]
    exact ((hv.2 1).2 0).2.2.1
  have h0 (a : D) : v a 2 1 0 = 0 := by rw [he]; fin_cases a <;> simp [tri]
  have h1 (a : D) : v a 2 1 1 = 0 := by rw [he]; fin_cases a <;> simp [tri]
  funext a
  rw [canonical3 _ (hv.2 a),hz,h0,h1]
  fin_cases a <;> simp [four,tri]

end Example

end

end PU2.YB
