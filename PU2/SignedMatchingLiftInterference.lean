module

public import PU2.SignedMatchingLiftTable

@[expose] public section


/-!
# Local destructive interference

Two available positions of an auxiliary pair have opposite signs.
On three nonreserved letters the two possible orders of flipping the
last two bits disagree in sign. These arguments are in arbitrary contexts.
-/
namespace PU2.MatchLift

noncomputable section

open Letter

variable {X : Type}

namespace Matching

abbrev Working (M : Matching X) (c : Fin 3) (b : Bool) :=
  (M.child c b).law.State

variable {M : Matching X} {c : Fin 3} {b : Bool} {f : Amp (Letter X)}
  (hf : M.Working c b f)

include hf

lemma travel (l r : List (Letter X)) (t : Fin 3) (x y : X) (a d : Bool) :
    f (l ++ W t x a :: V y d :: r) = f (l ++ V y d :: W (t+1) x a :: r) :=
  ((M.child_state c b f).mp hf).2.2.1 _ _ _ _ _ _ _

lemma back (l r : List (Letter X)) (t : Fin 3) (x y : X) (a d : Bool) :
    f (l ++ V y d :: W t x a :: r) = f (l ++ W (t-1) x a :: V y d :: r) := by
  simpa using (travel hf l r (t-1) x y a d).symm

lemma flip (l r : List (Letter X)) (t s : Fin 3) (x y : X) (a d : Bool)
    (h : ¬M.reserved t s x y) :
    f (l ++ W t x a :: W s y d :: r) = spin c t a * f (l ++ W t x a :: W s y (!d) :: r) :=
  ((M.child_state c b f).mp hf).2.2.2 _ _ _ _ _ _ _ _ h

lemma unreserve (l r : List (Letter X)) (t s : Fin 3) (x y : X) (a d : Bool)
    (h : M.reserved t s x y) :
    f (l ++ W t x a :: W s y d :: r) = f (l ++ V x a :: V y d :: r) := by
  obtain ⟨rfl,rfl,h⟩ := h
  exact (((M.child_state c b f).mp hf).2.1 _ _ _ _ _ _ h).symm

lemma pass_two (l r : List (Letter X)) (t s : Fin 3) (x y z : X) (a d e : Bool) :
    f (l ++ V z e :: W t x a :: W s y d :: r) =
    f (l ++ W (t-1) x a :: W (s-1) y d :: V z e :: r) := by
  rw [back hf]
  simpa only [List.append_assoc,List.singleton_append] using
    back hf (l++[W (t-1) x a]) r s y z d e

lemma two_two (hc : c ≠ 0) (r : List (Letter X)) (t s : Fin 3)
    (x y z w : X) (a d e g : Bool) :
    f (V w g :: V z e :: W t x a :: W s y d :: r) = 0 := by
  let A := fun u => f (V w g :: V z e :: W t x a :: W s y u :: r)
  have p0 (h : t ≠ 0) : A d = spin c t a * A (!d) :=
    flip hf [V w g,V z e] r t s x y a d (fun he => h he.1)
  have h1 (u) : A u = f (V w g :: W (t-1) x a :: W (s-1) y u :: V z e :: r) :=
    pass_two hf [V w g] r t s x y z a u e
  have p1 (h : t-1 ≠ 0) : A d = spin c (t-1) a * A (!d) := by
    rw [h1,h1]
    exact flip hf [V w g] (V z e :: r) _ _ _ _ _ _ (fun he => h he.1)
  have h2 (u) : A u =
      f (W (t-1-1) x a :: W (s-1-1) y u :: V w g :: V z e :: r) :=
    (h1 u).trans (pass_two hf [] (V z e :: r) _ _ _ _ _ _ _ _)
  have p2 (h : t-1-1 ≠ 0) : A d = spin c (t-1-1) a * A (!d) := by
    rw [h2,h2]
    exact flip hf [] (V w g :: V z e :: r) _ _ _ _ _ _ (fun he => h he.1)
  have cases3 : ∀ i : Fin 3, i = t ∨ i = t-1 ∨ i = t-1-1 := by
    clear p0 p1 p2 h1 h2
    fin_cases t <;> decide
  have every (i : Fin 3) (hi : i ≠ 0) : A d = spin c i a * A (!d) := by
    rcases cases3 i with rfl|rfl|rfl
    · exact p0 hi
    · exact p1 hi
    · exact p2 hi
  change A d = 0
  have he := every 1 (by decide)
  rw [spin_opposite hc,neg_mul] at he
  linear_combination (he + every 2 (by decide)) / 2

lemma three (r : List (Letter X)) (t s u : Fin 3)
    (x y z : X) (a d e : Bool) (h1 : ¬M.reserved t s x y) (h2 : ¬M.reserved s u y z) :
    f (W t x a :: W s y d :: W u z e :: r) = 0 := by
  let A := fun j k => f (W t x a :: W s y j :: W u z k :: r)
  have h (j k) : A j k = spin c s j * A j (!k) :=
    flip hf [W t x a] r s u y z j k h2
  have g (k) : A d k = spin c t a * A (!d) k :=
    flip hf [] (W u z k::r) t s x y a d h1
  have hh := h (!d) e
  rw [spin_flip,neg_mul] at hh
  change A d e = 0
  linear_combination (h d e + g e + spin c s d * g (!e) + spin c t a * hh) / 2

lemma one_three (r : List (Letter X)) (t s u : Fin 3)
    (x y z w : X) (a d e g : Bool) :
    f (V w g :: W t x a :: W s y d :: W u z e :: r) = 0 := by
  by_cases hs : s = 0
  · have he := pass_two hf [] (W u z e::r) t s x y w a d g
    have he' := back hf [W (t-1) x a,W (s-1) y d] r u z w e g
    have hn : s-1 ≠ 0 := by subst s;decide
    exact he.trans (he'.trans (three hf (V w g::r) _ _ _ _ _ _ _ _ _
      (fun h => hn h.2.1) (fun h => hn h.1)))
  · have hh := three (hf.inside [V w g] []) r t s u x y z a d e
      (fun h => hs h.2.1) (fun h => hs h.1)
    simpa using hh

end Matching

abbrev Bit (X : Type) := X × Bool
abbrev Aux (X : Type) := Fin 3 × X × Bool

def phys (p : Bit X) : Letter X := V p.1 p.2
def aux (q : Aux X) : Letter X := W q.1 q.2.1 q.2.2

def keep : Letter X → Option X
  | V x _ => some x
  | W _ _ _ => none

def count : Letter X → ℕ
  | V _ _ => 0
  | W _ _ _ => 1

def weight (w : List (Letter X)) := (w.map count).sum

@[simp] lemma weight_cons (x : Letter X) (w : List (Letter X)) :
    weight (x::w) = count x + weight w := by simp [weight]

@[simp] lemma weight_nil : weight ([] : List (Letter X)) = 0 := rfl

@[simp] lemma weight_append (u v : List (Letter X)) :
    weight (u++v) = weight u + weight v := by simp [weight]

@[simp] lemma weight_phys (u : List (Bit X)) : weight (u.map phys) = 0 := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [phys,count] at ih ⊢;exact ih

@[simp] lemma weight_aux (v : List (Aux X)) : weight (v.map aux) = v.length := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [List.map_cons,weight_cons,ih,List.length_cons,add_comm];rfl

@[simp] lemma keep_phys (u : List (Bit X)) :
    (u.map phys).filterMap keep = u.map Prod.fst := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [phys,keep] at ih ⊢;exact ih

namespace Matching

variable {M : Matching X} {c : Fin 3} {b : Bool} {f : Amp (Letter X)}
  (hf : M.Working c b f)

include hf

def advance : Fin 3 → ℕ → Fin 3
  | t,0 => t
  | t,k+1 => advance (t+1) k

lemma bubble (l r : List (Letter X)) (t : Fin 3) (x : X) (a : Bool) (u : List (Bit X)) :
    f (l ++ W t x a :: (u.map phys ++ r)) =
      f (l ++ u.map phys ++ W (advance t u.length) x a :: r) := by
  induction u generalizing l t with
  | nil => simp [advance]
  | cons p u ih =>
    rcases p with ⟨y,d⟩
    simp only [List.map_cons,phys,List.cons_append,List.length_cons]
    rw [travel hf]
    have hh := ih (l++[V y d]) (t+1)
    rw [advance]
    simpa only [List.append_assoc,List.singleton_append,phys] using hh

/-- Collect physical letters first. Tags are retained exactly, even at a boundary. -/
lemma collect (w : List (Letter X)) :
    ∃ u : List (Bit X), ∃ v : List (Aux X),
      f w = f (u.map phys ++ v.map aux) ∧ w.length = u.length + v.length ∧
      w.filterMap keep = u.map Prod.fst ∧ weight w = v.length := by
  induction w generalizing f with
  | nil => exact ⟨[],[],rfl,rfl,rfl,rfl⟩
  | cons a w ih =>
    obtain ⟨u,v,he,hl,hk,hw⟩ := ih (hf.inside [a] [])
    simp only [List.singleton_append,List.append_nil] at he
    cases a with
    | V x t =>
      refine ⟨(x,t)::u,v,he,?_,?_,?_⟩
      · simp only [List.length_cons,hl];omega
      · simp [keep,hk]
      · simp [count,hw]
    | W t x a =>
      refine ⟨u,(advance t u.length,x,a)::v,he.trans (bubble hf [] (v.map aux) t x a u),?_,?_,?_⟩
      · simp only [List.length_cons,hl];omega
      · simp [List.filterMap_cons,keep,hk]
      · simp [count,hw,add_comm]

lemma many_physical (hc : c ≠ 0) (w : List (Letter X)) (ha : 2 ≤ weight w)
    (hp : weight w + 2 ≤ w.length) : f w = 0 := by
  obtain ⟨u,v,he,hl,_,hw⟩ := collect hf w
  have hu : 2 ≤ u.length := by omega
  have hv : 2 ≤ v.length := by omega
  obtain ⟨l,y,z,h⟩ : ∃ l x y, u = l ++ [x,y] := by
    have hu' : 2 ≤ u.reverse.length := by simpa using hu
    generalize hh : u.reverse = a at hu'
    rcases a with _|⟨x,_|⟨y,l⟩⟩ <;> simp at hu'
    exact ⟨l.reverse,y,x,by simpa using congrArg List.reverse hh⟩
  subst u
  rcases v with _|⟨⟨t,x,a⟩,_|⟨⟨s,w',d⟩,v⟩⟩ <;> simp at hv
  rw [he,List.map_append,List.append_assoc]
  simpa [phys,aux] using two_two (hf.inside (l.map phys) []) hc (v.map aux) t s x w' z.1 y.1 a d z.2 y.2

lemma vanish (hc : c ≠ 0) (w : List (Letter X)) (hn : 4 ≤ w.length)
    (ha : 2 ≤ weight w) : f w = 0 := by
  by_cases hp : weight w + 2 ≤ w.length
  · exact many_physical hf hc w ha hp
  obtain ⟨u,v,he,hl,_,hw⟩ := collect hf w
  have hu : u.length ≤ 1 := by omega
  have hv : 3 ≤ v.length := by omega
  rcases v with _|⟨⟨t,x,a⟩,_|⟨⟨s,y,d⟩,_|⟨⟨p,z,e⟩,v⟩⟩⟩ <;> simp at hv
  rw [he]
  rcases u with _|⟨⟨w',g⟩,_|⟨u,r'⟩⟩
  · have hv' : 1 ≤ v.length := by simp at hl;omega
    by_cases h1 : M.reserved t s x y
    · apply (unreserve hf [] (W p z e :: v.map aux) t s x y a d h1).trans
      apply many_physical hf hc <;> simp [count] <;> omega
    by_cases h2 : M.reserved s p y z
    · apply (unreserve hf [W t x a] (v.map aux) s p y z d e h2).trans
      apply many_physical hf hc <;> simp [count] <;> omega
    exact three hf (v.map aux) t s p x y z a d e h1 h2
  · exact one_three hf (v.map aux) t s p x y z w' a d e g
  · simp at hu

end Matching

end

end PU2.MatchLift
