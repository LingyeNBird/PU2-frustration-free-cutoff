module

public import PU2.InvolutiveYangBaxterExampleDims

@[expose] public section


/-!
# Computing the actual cycle traces of the three-dimensional example

All off-diagonal swaps change the second letter. On a diagonal matrix
entry of the ascending word the last swap must therefore be diagonal.
Taking off this letter gives the three-dimensional transfer exactly.
-/
namespace PU2.YB.Example

open Finset
open scoped Matrix

noncomputable section

def T (x y : D) : ℂ :=
  if perm (y,x) = (y,x) then sign (y,x) else 0

lemma unchanged (p : Pair) : (perm p).2 = p.2 → perm p = p := by
  revert p; decide

lemma eval_slot {n : ℕ} (i : ℕ) (hi : i+1 < n) (v : Word 3 n → ℂ) (t : Word 3 n) :
    (slots Y n i *ᵥ v) t =
    sign (t ⟨i,by omega⟩,t ⟨i+1,hi⟩) *
      v (patch t i hi (perm (t ⟨i,by omega⟩,t ⟨i+1,hi⟩))) := by
  rw [slot_patch _ _ hi]
  simp [Y]

lemma test_last {n : ℕ} (i : ℕ) (hi : i+1 < n) (x y : Word 3 n)
    (he : x ⟨i+1,hi⟩ = y ⟨i+1,hi⟩) :
    (slots Y n i *ᵥ Pi.single x 1) y =
    T (x ⟨i+1,hi⟩) (x ⟨i,by omega⟩) * (Pi.single x 1 : Word 3 n → ℂ) y := by
  let p : Pair := (y ⟨i,by omega⟩,y ⟨i+1,hi⟩)
  rw [eval_slot i hi]
  by_cases hh : perm p = p
  · rw [show perm (y ⟨i,by omega⟩,y ⟨i+1,hi⟩) = p from hh]
    have hx : patch y i hi p = y := setTwoQ_self y ⟨i,by omega⟩ ⟨i+1,hi⟩
    rw [hx]
    by_cases hy : y = x
    · subst x; rw [T,ite_eq_left hh]
    · simp [hy]
  · have hx : patch y i hi (perm p) ≠ x := by
      intro h
      apply hh
      apply unchanged
      have ht := congrArg Prod.snd (patch_get y i hi (perm p))
      rw [h] at ht
      exact ht.symm.trans he
    change sign p * (Pi.single x 1 : Word 3 n → ℂ) (patch y i hi (perm p)) = _
    rw [Pi.single_eq_of_ne hx,mul_zero]
    by_cases hy : y = x
    · subst x; rw [T,ite_eq_right hh,zero_mul]
    · simp [hy]

def lastLetter (k : ℕ) (x : Word 3 (k+1)) : D := x ⟨k,by omega⟩

def diag (k : ℕ) (x : Word 3 (k+1)) := rise (slots Y (k+1)) 0 k x x

lemma diag_step (k : ℕ) (a : Word 3 (k+1)) (b : Word 3 1) :
    diag (k+1) ((cut 3 (k+1) 1).symm (a,b)) = T (b 0) (lastLetter k a) * diag k a := by
  let e := cut 3 (k+1) 1
  let f := fun a => e.symm (a,b)
  let S := slots Y (k+1+1)
  let v : Word 3 (k+1+1) → ℂ := Pi.single (f a) 1
  have he : Acts f (rise S 0 k) (rise (slots Y (k+1)) 0 k) := by
    apply Acts.asc
    intro j hj
    exact acts_left Y b _ (by omega)
  have hlast (x : Word 3 (k+1)) : f x ⟨k+1,by omega⟩ = b 0 :=
    right_get x b 0 (by decide)
  have hprev : f a ⟨k,by omega⟩ = lastLetter k a := left_get a b k (by omega)
  have hin : Function.Injective f := fun x y h => congrArg Prod.fst (e.symm.injective h)
  have ht : (S k *ᵥ v) ∘ f = T (b 0) (lastLetter k a) • Pi.single a 1 := by
    funext u
    rw [Function.comp_apply,test_last k (by omega) _ _ ((hlast a).trans (hlast u).symm),
      hlast,hprev]
    simp [Pi.single_apply,hin.eq_iff]
  have hh := congrFun (he (S k *ᵥ v)) a
  rw [Function.comp_apply,Matrix.mulVec_mulVec,ht,Matrix.mulVec_smul] at hh
  simp only [v,Matrix.mulVec_single_one,Matrix.col_apply,Pi.smul_apply,smul_eq_mul] at hh
  unfold diag
  rw [rise_snoc,zero_add]
  exact hh

def mass (k : ℕ) (x : D) :=
  ∑ a : Word 3 (k+1), if lastLetter k a = x then diag k a else 0

def letters : Word 3 1 ≃ D where
  toFun x := x 0
  invFun x := ![x]
  left_inv x := by funext i;fin_cases i; rfl
  right_inv _ := rfl

@[simp] lemma letters_zero (x : D) : letters.symm x 0 = x := rfl

lemma mass_zero (x : D) : mass 0 x = 1 := by
  unfold mass
  rw [← Equiv.sum_comp letters.symm]
  have ht (y : D) : lastLetter 0 (letters.symm y) = y := rfl
  simp [ht,diag,rise]

lemma trace_mass (k : ℕ) : moment Y k = ∑ x, mass k x := by
  unfold mass
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,mem_univ,ite_true]
  rfl

lemma mass_step (k : ℕ) (x : D) : mass (k+1) x = ∑ y, T x y * mass k y := by
  unfold mass
  rw [← Equiv.sum_comp (cut 3 (k+1) 1).symm,Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp letters.symm]
  have he (y) : lastLetter (k+1) ((cut 3 (k+1) 1).symm (a,letters.symm y)) = y :=
    (right_get a (letters.symm y) 0 (by decide)).trans (letters_zero y)
  simp [he,diag_step]

lemma mass_array (k : ℕ) :
    mass (k+1) = ![-mass k 0 + mass k 1, -mass k 0 + mass k 2, -mass k 2] := by
  funext x
  rw [mass_step,Fin.sum_univ_three]
  fin_cases x <;> simp [T,sign,perm]

lemma first_three :
    moment Y 0 = 3 ∧ moment Y 1 = -1 ∧ moment Y 2 = 0 ∧ moment Y 3 = -1 := by
  simp only [trace_mass,Fin.sum_univ_three]
  norm_num [mass_array,mass_zero]

lemma recurrence (k : ℕ) :
    moment Y (k+4) + 3 * moment Y (k+3) + 4 * moment Y (k+2) +
      3 * moment Y (k+1) + moment Y k = 0 := by
  simp [trace_mass,Fin.sum_univ_three,mass_array]
  ring

lemma no_braid : ¬ Braid Y := by
  intro hb
  let v : Word 3 3 → ℂ := fun _ => 1
  have he := congrFun (congrArg (fun A : Sq (Word 3 3) => A *ᵥ v) hb) ![1,0,0]
  simp only [← Matrix.mulVec_mulVec,eval_slot 0 (by decide : 0+1 < 3),
    eval_slot 1 (by decide : 1+1 < 3)] at he
  norm_num [sign,perm,v,patch,setTwoQ] at he

end

end PU2.YB.Example
