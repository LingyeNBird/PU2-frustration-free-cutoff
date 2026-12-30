module

public import PU2.InvolutiveYangBaxterSites
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section


/-!
# Traces on disjoint intervals

We separate the two intervals by a literal bijection on words. Restricting
the action to a fixed background avoids tensor-product associativity casts.
-/
namespace PU2.YB

open scoped Matrix

noncomputable section

lemma disjoint_trace {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (e : α ≃ β × γ) {A B : Sq α} {P : Sq β} {Q : Sq γ}
    (ha : ∀ j, Acts (fun i => e.symm (i,j)) A P)
    (hb : ∀ i, Acts (fun j => e.symm (i,j)) B Q) :
    (A*B).trace = P.trace * Q.trace := by
  classical
  have diag (i : β) (j : γ) : (A*B) (e.symm (i,j)) (e.symm (i,j)) = P i i * Q j j := by
    let w : α → ℂ := Pi.single (e.symm (i,j)) 1
    have h0 : (A*B) (e.symm (i,j)) (e.symm (i,j)) = (A *ᵥ (B *ᵥ w)) (e.symm (i,j)) := by
      rw [Matrix.mulVec_mulVec]
      simp [Matrix.mulVec,dotProduct,w,Pi.single_apply]
    have h1 (a : β) : (B *ᵥ w) (e.symm (a,j)) = if a = i then Q j j else 0 := by
      have he := congrFun (hb a w) j
      by_cases heq : a = i
      · subst a
        simpa [Matrix.mulVec,dotProduct,w,Pi.single_apply] using he
      · simpa [Matrix.mulVec,dotProduct,w,Pi.single_apply,heq] using he
    rw [h0]
    have he := congrFun (ha j (B *ᵥ w)) i
    change (A *ᵥ (B *ᵥ w)) (e.symm (i,j)) = ∑ x, P i x * (B *ᵥ w) (e.symm (x,j)) at he
    simpa [h1] using he
  simp only [Matrix.trace,Matrix.diag_apply]
  rw [← Equiv.sum_comp e.symm (fun x => (A*B) x x),Fintype.sum_prod_type,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by simp only [diag,Finset.mul_sum]

variable {d k l : ℕ}

def cut (d k l : ℕ) : Word d (k+l) ≃ Word d k × Word d l where
  toFun v := (fun i => v ⟨i,by omega⟩,fun j => v ⟨k+j,by omega⟩)
  invFun p i := if hi : i.val < k then p.1 ⟨i,hi⟩ else p.2 ⟨i.val-k,by omega⟩
  left_inv v := by
    funext i
    dsimp only
    split
    · rfl
    · congr 1
      ext
      dsimp
      omega
  right_inv p := by
    apply Prod.ext
    · funext i
      simp [i.isLt]
    · funext i
      simp

lemma left_get (a : Word d k) (b : Word d l) (i : ℕ) (hi : i < k) :
    (cut d k l).symm (a,b) ⟨i,by omega⟩ = a ⟨i,hi⟩ := by
  simp [cut,hi]

lemma right_get (a : Word d k) (b : Word d l) (i : ℕ) (hi : i < l) :
    (cut d k l).symm (a,b) ⟨k+i,by omega⟩ = b ⟨i,hi⟩ := by
  simp [cut]

lemma left_patch (a : Word d k) (b : Word d l) (i : ℕ) (hi : i+1 < k) (p) :
    patch ((cut d k l).symm (a,b)) i (by omega) p =
    (cut d k l).symm (patch a i hi p,b) := by
  apply (cut d k l).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · funext j
    change patch _ _ _ _ ⟨j,by omega⟩ = _
    simp only [patch,setTwoQ,Fin.ext_iff,left_get _ _ _ j.isLt]
  · funext j
    change patch _ _ _ _ ⟨k+j,by omega⟩ = _
    simp only [patch,setTwoQ,Fin.ext_iff,right_get _ _ _ j.isLt]
    split_ifs <;> first | rfl | omega

lemma right_patch (a : Word d k) (b : Word d l) (j : ℕ) (hj : j+1 < l) (p) :
    patch ((cut d k l).symm (a,b)) (k+j) (by omega) p =
    (cut d k l).symm (a,patch b j hj p) := by
  apply (cut d k l).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · funext i
    change patch _ _ _ _ ⟨i,by omega⟩ = _
    simp only [patch,setTwoQ,Fin.ext_iff,left_get _ _ _ i.isLt]
    split_ifs <;> first | rfl | omega
  · funext i
    change patch _ _ _ _ ⟨k+i,by omega⟩ = _
    simp only [patch,setTwoQ,Fin.ext_iff,right_get _ _ _ i.isLt,Nat.add_assoc,
      Nat.add_right_inj]

lemma acts_left (Y : TwoQuditOp d) (b : Word d l) (i : ℕ) (hi : i+1 < k) :
    Acts (fun a => (cut d k l).symm (a,b)) (slots Y (k+l) i) (slots Y k i) := by
  intro v
  funext a
  rw [Function.comp_apply,slot_patch Y i (by omega),slot_patch Y i hi]
  simp only [left_get _ _ _ hi,left_get _ _ _ (by omega : i < k),left_patch _ _ _ hi,
    Function.comp_apply]

lemma acts_right (Y : TwoQuditOp d) (a : Word d k) (j : ℕ) (hj : j+1 < l) :
    Acts (fun b => (cut d k l).symm (a,b)) (slots Y (k+l) (k+j)) (slots Y l j) := by
  intro v
  funext b
  rw [Function.comp_apply,slot_patch Y (k+j) (by omega),slot_patch Y j hj]
  simp only [Nat.add_assoc k j 1,right_get _ _ _ hj,right_get _ _ _ (by omega : j < l),right_patch _ _ _ hj,
    Function.comp_apply]

/-- Moment indexed from zero, so the zeroth moment is d. -/
def moment (Y : TwoQuditOp d) (r : ℕ) : ℂ := (rise (slots Y (r+1)) 0 r).trace

lemma moment_zero (Y : TwoQuditOp d) : moment Y 0 = d := by
  simp [moment,rise,Word]

lemma split_trace (Y : TwoQuditOp d) (k r : ℕ) :
    (avg (slots Y (k+(r+1))) k * rise (slots Y (k+(r+1))) k r).trace =
      (avg (slots Y k) k).trace * moment Y r := by
  apply disjoint_trace (cut d k (r+1))
  · intro b
    exact Acts.average (acts_left Y b)
  · intro a
    apply Acts.asc
    intro j hj
    rw [zero_add]
    exact acts_right Y a j (by omega)

lemma rise_trace_add (Y : TwoQuditOp d) (r k : ℕ) :
    (rise (slots Y (r+1+k)) 0 r).trace = moment Y r * (d:ℂ)^k := by
  have he : (1 : Sq (Word d k)).trace = (d:ℂ)^k := by simp [Word]
  rw [← he]
  conv_lhs => rw [← mul_one (rise _ _ _)]
  apply disjoint_trace (cut d (r+1) k)
  · intro b
    apply Acts.asc
    intro j hj
    exact acts_left Y b _ (by omega)
  · exact fun _ => Acts.one

lemma rise_trace (Y : TwoQuditOp d) (r n : ℕ) (h : r < n) :
    (rise (slots Y n) 0 r).trace = moment Y r * (d:ℂ)^(n-(r+1)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  simpa using rise_trace_add Y r k

end

end PU2.YB
