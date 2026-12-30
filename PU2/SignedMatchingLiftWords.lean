module

public import PU2.QuadAlg
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.FinCases

@[expose] public section


/-!
# Quadratic pair laws in arbitrary contexts

States are extended by zero outside a single length when coming from a
tensor. Allowing all lengths at once makes restriction to a context literal.
The equalities below use the canonical PU2 chain and ring predicates.
-/
namespace PU2.MatchLift

noncomputable section

abbrev Pair (X : Type) := X × X
abbrev Amp (X : Type) := List X → ℂ

structure Law (X : Type) where
  ok : (Pair X → ℂ) → Prop
  zero : ok 0

namespace Law

variable {X : Type} (K : Law X)

def State (f : Amp X) : Prop :=
  ∀ l r, K.ok (fun p => f (l ++ p.1 :: p.2 :: r))

def Ring (f : Amp X) : Prop :=
  K.State f ∧ ∀ r, K.ok (fun p => f (p.2 :: (r ++ [p.1])))

def Live (n : ℕ) : Prop := ∃ f, K.State f ∧ ∃ w, w.length = n ∧ f w ≠ 0

def Cyclic (n : ℕ) : Prop := ∃ f, K.Ring f ∧ ∃ w, w.length = n ∧ f w ≠ 0

def Cut (m : ℕ) : Prop := K.Live (m-1) ∧ ¬ K.Live m

variable {K} {f : Amp X} {n m : ℕ}

lemma State.inside (hf : K.State f) (l r : List X) :
    K.State (fun w => f (l ++ w ++ r)) := by
  intro a b
  simpa only [List.append_assoc,List.cons_append] using hf (l++a) (b++r)

lemma State.part (hf : K.State f) (l w r : List X) (hn : f (l ++ w ++ r) ≠ 0) :
    K.Live w.length := ⟨_,hf.inside l r,w,rfl,hn⟩

lemma Live.mono (h : K.Live n) (hm : m ≤ n) : K.Live m := by
  obtain ⟨f,hf,w,rfl,hn⟩ := h
  have hh := hf.part [] (w.take m) (w.drop m) (by simpa using hn)
  rwa [List.length_take,min_eq_left hm] at hh

lemma Live.of_one [Nonempty X] (K : Law X) : K.Live 1 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨fun w => if w.length = 1 then 1 else 0,?_,[x],rfl,by simp⟩
  intro a b
  have he : a.length + (b.length + 1 + 1) ≠ 1 := by omega
  simp only [List.length_append,List.length_cons,ite_eq_right he]
  exact K.zero

lemma Cut.at_least_two [Nonempty X] (h : K.Cut m) : 2 ≤ m := by
  by_contra he
  exact h.2 ((Live.of_one K).mono (by omega))

lemma Cyclic.openChain (h : K.Cyclic n) : K.Live n := by
  obtain ⟨f,hf,w,hw,hn⟩ := h
  exact ⟨f,hf.1,w,hw,hn⟩

end Law

variable {X : Type} {d n : ℕ}

/-- Identify a concrete kernel with a law after relabeling its letters. -/
def Realizes (e : X ≃ Fin d) (K : Law X) (h : TwoQuditOp d) : Prop :=
  ∀ v, v ∈ opKerQ h ↔ K.ok (fun p => v (e p.1,e p.2))

def spell (e : X ≃ Fin d) (t : Fin n → Fin d) : List X :=
  List.ofFn (fun i => e.symm (t i))

@[simp] lemma spell_len (e : X ≃ Fin d) (t : Fin n → Fin d) :
    (spell e t).length = n := List.length_ofFn

def readWord (e : X ≃ Fin d) (w : List X) (h : w.length = n) : Fin n → Fin d :=
  fun i => e (w[i.val]'(by omega))

@[simp] lemma spell_read (e : X ≃ Fin d) (w : List X) (h : w.length = n) :
    spell e (readWord e w h) = w := by
  apply List.ext_getElem
  · exact (spell_len _ _).trans h.symm
  · intro i hi hi'
    simp [spell,readWord]

@[simp] lemma read_spell (e : X ≃ Fin d) (t : Fin n → Fin d) :
    readWord e (spell e t) (spell_len _ _) = t := by
  funext i
  simp [spell,readWord]

def pull (e : X ≃ Fin d) (ψ : QState d (Fin n)) : Amp X :=
  fun w => if hw : w.length = n then ψ (readWord e w hw) else 0

@[simp] lemma pull_spell (e : X ≃ Fin d) (ψ : QState d (Fin n)) (t : Fin n → Fin d) :
    pull e ψ (spell e t) = ψ t := by
  rw [pull,dite_eq_left (spell_len e t),read_spell]

lemma spell_patch (e : X ≃ Fin d) (t : Fin n → Fin d) (i : Fin n) (hi : i.val+1 < n)
    (a b : X) :
    spell e (setTwoQ t i ⟨i.val+1,hi⟩ (e a) (e b)) =
    (spell e t).take i.val ++ a :: b :: (spell e t).drop (i.val+2) := by
  apply List.ext_getElem
  · simp [List.length_take,List.length_drop];omega
  intro j hj hk
  have hj' : j < n := by simpa using hj
  rw [List.getElem_append]
  simp only [List.length_take,spell_len,min_eq_left i.isLt.le]
  by_cases ha : j < i.val
  · simp [ha,spell,setTwoQ,Fin.ext_iff,show j ≠ i.val by omega,show j ≠ i.val+1 by omega]
  rw [dite_eq_right ha]
  by_cases hb : j = i.val
  · subst j; simp [spell,setTwoQ]
  by_cases hc : j = i.val+1
  · subst j
    simp [show i.val+1-i.val=1 by omega,spell,setTwoQ,Fin.ext_iff]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : i.val+2 ≤ j)
  subst j
  simp [spell,setTwoQ,Fin.ext_iff,show i.val+2+k-i.val=k+1+1 by omega,
    show i.val+2+k ≠ i.val by omega,show i.val+2+k ≠ i.val+1 by omega]

lemma spell_wrap (e : X ≃ Fin d) (t : Fin n → Fin d) (hn : 2 ≤ n) (a b : X) :
    spell e (setTwoQ t ⟨n-1,by omega⟩ ⟨0,by omega⟩ (e a) (e b)) =
    b :: (((spell e t).drop 1).take (n-2) ++ [a]) := by
  apply List.ext_getElem
  · simp;omega
  intro j hj hk
  have hj' : j < n := by simpa using hj
  cases j with
  | zero => simp [spell,setTwoQ,Fin.ext_iff,show 0 ≠ n-1 by omega]
  | succ j =>
    rw [List.getElem_cons_succ,List.getElem_append]
    simp only [List.length_take,List.length_drop,spell_len,min_eq_left (by omega : n-2 ≤ n-1)]
    by_cases hc : j < n-2
    · simp [hc,spell,setTwoQ,Fin.ext_iff,show j+1 ≠ n-1 by omega]
    · simp only [dite_eq_right hc,show j-(n-2)=0 by omega]
      simp [spell,setTwoQ,Fin.ext_iff,show j+1=n-1 by omega]

namespace Realizes

variable {K : Law X} {e : X ≃ Fin d} {h : TwoQuditOp d}
    (R : Realizes e K h)

include R

lemma from_state (f : Amp X) (hf : K.State f) :
    (fun t : Fin n → Fin d => f (spell e t)) ∈ GroundSpace1DOpenQ h n := by
  intro i hi
  have he : i ≠ ⟨i.val+1,hi⟩ := by intro h;have := congrArg Fin.val h;simp at this
  rw [applyTwoSiteQ_eq_zero_iff _ he]
  intro t
  rw [R]
  simp only [sliceQ,spell_patch e t i hi]
  exact hf _ _

lemma to_state [Nonempty X] (ψ : QState d (Fin n)) (hf : ψ ∈ GroundSpace1DOpenQ h n) :
    K.State (pull e ψ) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  intro l r
  by_cases hh : l.length + (r.length+1+1) = n
  · let w := l ++ x :: x :: r
    let t := readWord e w (by simpa [w] using hh : w.length = n)
    let i : Fin n := ⟨l.length,by omega⟩
    have hi : i.val+1 < n := by unfold i;dsimp;omega
    have he : i ≠ ⟨i.val+1,hi⟩ := by intro h;have := congrArg Fin.val h;simp at this
    have hp (a b : X) : spell e (setTwoQ t i ⟨i.val+1,hi⟩ (e a) (e b)) = l ++ a :: b :: r := by
      rw [spell_patch]
      simp [t,i,w]
    have hq := (R _).mp ((applyTwoSiteQ_eq_zero_iff h he ψ).mp (hf i hi) t)
    convert hq using 1
    funext p
    rw [← hp,pull_spell]
    rfl
  · simp only [pull,List.length_append,List.length_cons,dite_eq_right hh]
    exact K.zero

lemma open_iff [Nonempty X] (n : ℕ) : IsFF1DOpenQ h n ↔ K.Live n := by
  constructor
  · rintro ⟨ψ,hψ,hf⟩
    obtain ⟨t,ht⟩ := Function.ne_iff.mp hψ
    exact ⟨_,R.to_state ψ hf,spell e t,spell_len _ _,by rwa [pull_spell]⟩
  · rintro ⟨f,hf,w,hw,hn⟩
    refine ⟨_,?_,R.from_state f hf⟩
    intro he
    exact hn (by simpa using congrFun he (readWord e w hw))

lemma periodic_iff [Nonempty X] (hn : 2 ≤ n) : IsFF1DPeriodicQ h n ↔ K.Cyclic n := by
  obtain ⟨x⟩ := ‹Nonempty X›
  let z : Fin n := ⟨0,by omega⟩
  let u : Fin n := ⟨n-1,by omega⟩
  let next := fun i : Fin n => (⟨(i.val+1)%n,Nat.mod_lt _ (by omega)⟩ : Fin n)
  have hu : u ≠ z := by simp [u,z,Fin.ext_iff];omega
  have hnext : next u = z := by
    apply Fin.ext
    change (n-1+1)%n = 0
    rw [Nat.sub_add_cancel (by omega),Nat.mod_self]
  have hie (i : Fin n) (hi : i.val+1 < n) : next i = ⟨i.val+1,hi⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hi)
  constructor
  · rintro ⟨ψ,hψ,hf⟩
    obtain ⟨t,ht⟩ := Function.ne_iff.mp hψ
    have hff : ψ ∈ GroundSpace1DOpenQ h n := by
      intro i hi
      rw [← hie i hi]
      exact hf i
    refine ⟨_,⟨R.to_state ψ hff,?_⟩,spell e t,spell_len _ _,by rwa [pull_spell]⟩
    intro r
    by_cases hr : r.length+1+1 = n
    · let w := x :: (r ++ [x])
      let t' := readWord e w (by simpa [w] using hr : w.length = n)
      have hp (a b : X) : spell e (setTwoQ t' u z (e a) (e b)) = b :: (r ++ [a]) := by
        rw [spell_wrap e t' hn,show n-2=r.length by omega]
        simp [t',w]
      have hv : applyTwoSiteQ h u z ψ = 0 := by rw [← hnext]; exact hf u
      have hq := (R _).mp ((applyTwoSiteQ_eq_zero_iff h hu ψ).mp hv t')
      convert hq using 1
      funext p
      rw [← hp,pull_spell]
      rfl
    · simp only [pull,List.length_append,List.length_cons,List.length_nil,dite_eq_right hr]
      exact K.zero
  · rintro ⟨f,hf,w,hw,hnz⟩
    refine ⟨fun t => f (spell e t),?_,?_⟩
    · intro he
      exact hnz (by simpa using congrFun he (readWord e w hw))
    intro i
    change applyTwoSiteQ h i (next i) _ = 0
    by_cases hi : i.val+1 < n
    · rw [hie i hi]
      exact R.from_state f hf.1 i hi
    · have hiu : i = u := Fin.ext (show i.val = n-1 by omega)
      rw [hiu,hnext,applyTwoSiteQ_eq_zero_iff _ hu]
      intro t
      rw [R]
      simp only [sliceQ,u,z,spell_wrap e t hn]
      exact hf.2 _

end Realizes

end

end PU2.MatchLift
