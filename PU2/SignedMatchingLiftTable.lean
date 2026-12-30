module

public import PU2.SignedMatchingLiftOperator

@[expose] public section


/-!
# The complete signed matching

There are two physical bit copies and six auxiliary copies of each
letter. The switch c selects the sign at the first auxiliary tag.
With positive input every physical edge toggles the second bit. For
general signed input we can instead toggle only on a fixed pair, keeping
the original signed equations on each sheet of the nontrivial swaps.
-/
namespace PU2.MatchLift

noncomputable section
open Classical

inductive Letter (X : Type) where
  | V (x : X) (a : Bool)
  | W (t : Fin 3) (x : X) (a : Bool)

open Letter

variable {X : Type}

instance [Nonempty X] : Nonempty (Letter X) :=
  ⟨V (Classical.arbitrary X) false⟩

def splitLetter (X : Type) : Letter X ≃ Option (Fin 3) × X × Bool where
  toFun
    | V x a => (none,x,a)
    | W t x a => (some t,x,a)
  invFun
    | (none,x,a) => V x a
    | (some t,x,a) => W t x a
  left_inv u := by cases u <;> rfl
  right_inv := by rintro ⟨(_|t),x,a⟩ <;> rfl

instance [Fintype X] : Fintype (Letter X) :=
  Fintype.ofEquiv _ (splitLetter X).symm

lemma card_letter [Fintype X] : Fintype.card (Letter X) = 8 * Fintype.card X := by
  rw [Fintype.card_congr (splitLetter X)]
  simp
  ring

def spin (c t : Fin 3) (a : Bool) : ℂ :=
  if t = c then (if a then 1 else -1) else (if a then -1 else 1)

lemma spin_sign (c t : Fin 3) (a : Bool) : Sign (spin c t a) := by
  cases a <;> unfold spin <;> split <;> simp [Sign]

lemma spin_flip (c t : Fin 3) (a : Bool) : spin c t (!a) = -spin c t a := by
  cases a <;> unfold spin <;> split <;> simp

lemma spin_opposite {c : Fin 3} (hc : c ≠ 0) (a : Bool) :
    spin c 1 a = -spin c 2 a := by
  fin_cases c <;> cases a <;> first | contradiction | norm_num [spin]

namespace Matching

variable (M : Matching X) (c : Fin 3) (all : Bool)

def toggle (p : Pair X) (a : Bool) :=
  if all = true ∨ M.mate p = p then !a else a

lemma toggle_twice (p : Pair X) (a : Bool) :
    M.toggle all (M.mate p) (M.toggle all p a) = a := by
  simp only [toggle,M.inv p]
  by_cases he : M.mate p = p
  · simp [he]
  · simp [he,Ne.symm he];split <;> simp

def reserved (t s : Fin 3) (x y : X) := t = 0 ∧ s = 0 ∧ M.ban (x,y)

def childMate : Pair (Letter X) → Pair (Letter X)
  | (V x a,V y b) =>
      if M.ban (x,y) then (W 0 x a,W 0 y b)
      else (V (M.mate (x,y)).1 a, V (M.mate (x,y)).2 (M.toggle all (x,y) b))
  | (W t x a,V y b) => (V y b,W (t+1) x a)
  | (V y b,W t x a) => (W (t-1) x a,V y b)
  | (W t x a,W s y b) =>
      if M.reserved t s x y then (V x a,V y b)
      else (W t x a,W s y (!b))

def childSign : Pair (Letter X) → ℂ
  | (V x _,V y _) => if M.ban (x,y) then 1 else M.sign (x,y)
  | (W _ _ _,V _ _) => 1
  | (V _ _,W _ _ _) => 1
  | (W t x a,W s y _) => if M.reserved t s x y then 1 else spin c t a

lemma child_inv : Function.Involutive (M.childMate all) := by
  rintro ⟨(⟨x,a⟩|⟨t,x,a⟩),(⟨y,b⟩|⟨s,y,b⟩)⟩
  · by_cases h : M.ban (x,y)
    · simp [childMate,reserved,h]
    · have hn := mt (M.invariant (x,y)).mp h
      simp only [childMate,ite_eq_right h,Prod.mk.eta,ite_eq_right hn,M.inv _,toggle_twice]
  · simp [childMate]
  · simp [childMate]
  · by_cases h : M.reserved t s x y
    · obtain ⟨rfl,rfl,hb⟩ := h
      simp [childMate,reserved,hb]
    · simp [childMate,h]

lemma child_same (p : Pair (Letter X)) :
    M.childSign c (M.childMate all p) = M.childSign c p := by
  rcases p with ⟨(⟨x,a⟩|⟨t,x,a⟩),(⟨y,b⟩|⟨s,y,b⟩)⟩
  · by_cases h : M.ban (x,y)
    · simp [childMate,childSign,reserved,h]
    · have hn := mt (M.invariant (x,y)).mp h
      simp only [childMate,childSign,ite_eq_right h,Prod.mk.eta,ite_eq_right hn,M.same]
  · rfl
  · rfl
  · by_cases h : M.reserved t s x y
    · obtain ⟨rfl,rfl,hb⟩ := h
      simp [childMate,childSign,reserved,hb]
    · simp [childMate,childSign,h]

lemma child_free (p : Pair (Letter X)) : M.childMate all p ≠ p := by
  rcases p with ⟨(⟨x,a⟩|⟨t,x,a⟩),(⟨y,b⟩|⟨s,y,b⟩)⟩
  · by_cases h : M.ban (x,y)
    · simp [childMate,h]
    intro he
    rw [childMate,ite_eq_right h] at he
    simp only [Prod.mk.injEq,V.injEq] at he
    have hm : M.mate (x,y) = (x,y) := Prod.ext he.1.1 he.2.1
    have hf := he.2.2
    simp [toggle,hm] at hf
  · simp [childMate]
  · simp [childMate]
  · by_cases h : M.reserved t s x y <;> simp [childMate,h]

def child : Matching (Letter X) where
  ban _ := False
  mate := M.childMate all
  sign := M.childSign c
  inv := M.child_inv all
  invariant _ := Iff.rfl
  signs := by
    rintro ⟨(⟨x,a⟩|⟨t,x,a⟩),(⟨y,b⟩|⟨s,y,b⟩)⟩
    · rw [childSign]; split
      · exact .inl rfl
      · exact M.signs _
    · exact .inl rfl
    · exact .inl rfl
    · rw [childSign]; split
      · exact .inl rfl
      · exact spin_sign _ _ _
  same := M.child_same c all
  fixed p h := (M.child_free all p h).elim

theorem child_complete : (M.child c all).Complete :=
  ⟨fun _ => id,M.child_free all⟩

abbrev C := M.child 2 true
abbrev C₁ := M.child 1 true
abbrev signedChild := M.child 2 false

/-- Four families of equations suffice. For mixed pairs one orientation
is enough because the other direction is the inverse transport. -/
theorem child_state (f : Amp (Letter X)) :
    (M.child c all).law.State f ↔
    (∀ l r x y a b, ¬M.ban (x,y) →
      f (l ++ V x a :: V y b :: r) = M.sign (x,y) *
        f (l ++ V (M.mate (x,y)).1 a ::
          V (M.mate (x,y)).2 (M.toggle all (x,y) b) :: r)) ∧
    (∀ l r x y a b, M.ban (x,y) →
      f (l ++ V x a :: V y b :: r) = f (l ++ W 0 x a :: W 0 y b :: r)) ∧
    (∀ l r t x y a b, f (l ++ W t x a :: V y b :: r) = f (l ++ V y b :: W (t+1) x a :: r)) ∧
    (∀ l r t s x y a b, ¬M.reserved t s x y →
      f (l ++ W t x a :: W s y b :: r) =
        spin c t a * f (l ++ W t x a :: W s y (!b) :: r)) := by
  constructor
  · intro hf
    refine ⟨?_,?_,?_,?_⟩
    · intro l r x y a b hn
      simpa [child,childMate,childSign,hn] using State_eq hf (V x a,V y b) l r
    · intro l r x y a b hn
      simpa [child,childMate,childSign,hn] using State_eq hf (V x a,V y b) l r
    · intro l r t x y a b
      simpa [child,childMate,childSign] using State_eq hf (W t x a,V y b) l r
    · intro l r t s x y a b hn
      simpa [child,childMate,childSign,hn] using State_eq hf (W t x a,W s y b) l r
  · rintro ⟨hp,hb,hm,ha⟩ l r
    refine ⟨fun _ h => h.elim,?_⟩
    rintro ⟨(⟨x,a⟩|⟨t,x,a⟩),(⟨y,b⟩|⟨s,y,b⟩)⟩ _
    · by_cases h : M.ban (x,y)
      · simpa [child,childMate,childSign,h] using hb l r x y a b h
      · simpa [child,childMate,childSign,h] using hp l r x y a b h
    · simpa [child,childMate,childSign] using (hm l r (s-1) y x b a).symm
    · simpa [child,childMate,childSign] using hm l r t x y a b
    · by_cases h : M.reserved t s x y
      · obtain ⟨rfl,rfl,h⟩ := h
        simpa [child,childMate,childSign,reserved,h] using (hb l r x y a b h).symm
      · simpa [child,childMate,childSign,h] using ha l r t s x y a b h

end Matching

end

end PU2.MatchLift
