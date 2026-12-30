module

public import PU2.SignedMatchingLiftProjection

@[expose] public section


/-!
# The short open exception and the exact first zero

The three possible positions of a single physical letter give a balanced
component in degree three. This calculation ignores payloads and works
for both nonzero choices of the distinguished tag.
-/
namespace PU2.MatchLift

noncomputable section

open Letter

namespace Short

abbrev Mark := Option (Fin 3 × Bool)

def mark {X : Type} : Letter X → Mark
  | V _ _ => none
  | W t _ a => some (t,a)

def accept (c : Fin 3) : List Mark → Bool
  | [none,some (t,a),some (s,_)] => decide (t = c-1 ∧ a = false ∧ s = c)
  | [some (t,a),none,some (s,_)] => decide (t = c-1-1 ∧ a = false ∧ s = c)
  | [some (t,a),some (s,_),none] => decide (t = c-1-1 ∧ a = false ∧ s = c-1)
  | _ => false

def evalBit (z : Bool) : ℂ := if z then 1 else 0

def witness (X : Type) (c : Fin 3) : Amp (Letter X) := fun w => evalBit (accept c (w.map mark))

def check (c : Fin 3) (f : Mark → Mark → Bool) : Bool :=
  !f none none &&
  (decide (∀ a b, f (some (0,a)) (some (0,b)) = false)) &&
  (decide (∀ t a, f (some (t,a)) none = f none (some (t+1,a)))) &&
  (decide (∀ t s a b, f (some (t,a)) (some (s,b)) = f (some (t,a)) (some (s,!b)) ∧
    (f (some (t,a)) (some (s,b)) = true → a = decide (t = c))))

set_option maxHeartbeats 1500000 in
lemma test : ∀ c : Fin 3, c ≠ 0 → ∀ z : Mark,
    check c (fun a b => accept c [z,a,b]) = true ∧
      check c (fun a b => accept c [a,b,z]) = true := by
  decide +kernel

lemma anywhere (c : Fin 3) (hc : c ≠ 0) (l r : List Mark) :
    check c (fun a b => accept c (l++a::b::r)) = true := by
  have zero : check c (fun _ _ => false) = true := by
    fin_cases c <;> decide
  rcases l with _|⟨z,_|⟨y,l⟩⟩
  · rcases r with _|⟨z,_|⟨y,r⟩⟩
    · have he : (fun a b => accept c ([]++a::b::[])) = fun _ _ => false := by
        funext a b;cases a <;> cases b <;> rfl
      rwa [he]
    · exact (test c hc z).2
    · have he : (fun a b => accept c ([]++a::b::z::y::r)) = fun _ _ => false := by
        funext a b
        cases a <;> cases b <;> cases z <;> rfl
      rwa [he]
  · cases r with
    | nil => exact (test c hc z).1
    | cons x r =>
      have he : (fun a b => accept c ([z]++a::b::x::r)) = fun _ _ => false := by
        funext a b
        cases a <;> cases b <;> cases z <;> rfl
      rwa [he]
  · have he : (fun a b => accept c ((z::y::l)++a::b::r)) = fun _ _ => false := by
      funext a b
      have hh : ∀ p q r s : Mark, ∀ u, accept c (p::q::r::s::u) = false := by
        intro p q r s u;cases p <;> cases q <;> cases r <;> rfl
      cases l with
      | nil => exact hh _ _ _ _ _
      | cons x l =>
        cases l <;> exact hh _ _ _ _ _
    rwa [he]

lemma spin_ok (c t : Fin 3) (a : Bool) (h : a = decide (t = c)) : spin c t a = 1 := by
  subst a
  by_cases e : t = c <;> simp [spin,e]

lemma local_state {X : Type} (M : Matching X) (c : Fin 3) (hc : c ≠ 0) (b : Bool) :
    M.Working c b (witness X c) := by
  intro l r
  let g := fun a d => accept c (l.map mark ++ a :: d :: r.map mark)
  have he : check c g = true := anywhere c hc _ _
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at he
  obtain ⟨⟨⟨hp,hr⟩,hm⟩,ha⟩ := he
  have hh (x y : Letter X) :
      witness X c (l++x::y::r) = evalBit (g (mark x) (mark y)) := by
    simp [witness,g]
  refine ⟨fun _ h => h.elim,?_⟩
  rintro ⟨(⟨x,i⟩|⟨t,x,i⟩),(⟨y,j⟩|⟨s,y,j⟩)⟩ _
  · by_cases h : M.ban (x,y)
    · simp [Matching.child,Matching.childMate,Matching.childSign,h,hh,mark,hp,hr]
    · simp [Matching.child,Matching.childMate,Matching.childSign,h,hh,mark,hp,evalBit]
  · have h' := hm (s-1) j
    rw [sub_add_cancel] at h'
    simp [Matching.child,Matching.childMate,Matching.childSign,hh,mark,h']
  · simp [Matching.child,Matching.childMate,Matching.childSign,hh,mark,hm]
  · by_cases h : M.reserved t s x y
    · obtain ⟨rfl,rfl,h⟩ := h
      simp [Matching.child,Matching.childMate,Matching.childSign,Matching.reserved,h,hh,mark,hp,hr]
    · have ht := ha t s i j
      simp only [Matching.child,Matching.childMate,Matching.childSign,ite_eq_right h,hh,mark,← ht.1]
      by_cases hq : g (some (t,i)) (some (s,j)) = true
      · rw [spin_ok c t i (ht.2 hq),one_mul]
      · simp [evalBit,hq]

end Short

namespace Matching

variable {X : Type} [Nonempty X] (M : Matching X) {c : Fin 3} {b : Bool} {m : ℕ}

theorem live_three (hc : c ≠ 0) : (M.child c b).law.Live 3 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨_,Short.local_state M c hc b,[V x false,W (c-1) x false,W c x false],
    rfl,by simp [Short.witness,Short.mark,Short.evalBit,Short.accept]⟩

theorem child_cut (hc : c ≠ 0) (hp : M.Positive ∨ b = false) (h : M.law.Cut m) :
    (M.child c b).law.Cut (max 4 (m+1)) := by
  have hm := h.at_least_two
  constructor
  · by_cases hh : m+1 ≤ 4
    · rw [max_eq_left hh]
      exact M.live_three hc
    · rw [max_eq_right (by omega : 4 ≤ m+1),Nat.add_sub_cancel]
      rw [open_iff hp hc (by omega : 4 ≤ m)]
      exact h.1
  · intro he
    have hh := (open_iff hp hc (le_max_left 4 (m+1))).mp he
    exact h.2 (hh.mono (by omega))

theorem all_iff (hc : c ≠ 0) (hp : M.Positive ∨ b = false) :
    (∀ n, (M.child c b).law.Live n) ↔ ∀ n, M.law.Live n := by
  refine ⟨fun h n => ?_,fun h n => live_flat c b (h n)⟩
  exact ((open_iff hp hc (by omega : 4 ≤ n+4)).mp (h _)).mono (by omega)

end Matching

end

end PU2.MatchLift
