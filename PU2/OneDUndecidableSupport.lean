module

public import PU2.OneDUndecidableProposals

@[expose] public section


/-!
# Supports of positive pair systems

A nonzero amplitude propagates across every equation in both directions.
Conversely, the indicator of a closed support satisfies all equations.
We work with supports and actual words until the matrix realization.
-/
namespace PU2.Sim
open Register

abbrev Word := List Letter
abbrev Language := Word → Prop

variable {Q R : Type} [Fintype Q] [Fintype R] [DecidableEq Q]

def Swap (E : Env Q R) (B : ROM Q R) (x y u v : Letter) :=
  Edge E B x y u v ∨ Edge E B u v x y

def LocalAt (M : CPU Q R) (E : Env Q R) (B : ROM Q R) (S : Language) (w : Word) :=
  ∀ (l : Word) x y (r : Word), w = l ++ x::y::r →
    Permit M E B x y ∧ ∀ u v, Swap E B x y u v → S (l ++ u::v::r)

def Stable (M : CPU Q R) (E : Env Q R) (B : ROM Q R) (S : Language) :=
  ∀ w, S w → LocalAt M E B S w

def Live (M : CPU Q R) (E : Env Q R) (B : ROM Q R) (n : ℕ) :=
  ∃ (S : Language), Stable M E B S ∧ ∃ w, w.length = n ∧ S w

def Cut (M : CPU Q R) (E : Env Q R) (B : ROM Q R) (n : ℕ) :=
  Live M E B (n-1) ∧ ¬ Live M E B n

variable {M : CPU Q R} {E : Env Q R} {B : ROM Q R} {S T : Language}
    {x y u v : Letter} {w l r : Word} {n m : ℕ}

lemma Swap.symm (h : Swap E B x y u v) : Swap E B u v x y := Or.symm h

lemma Swap.frame (h : Swap E B x y u v) :
    x.j = u.j ∧ y.j = v.j ∧ x.role.left = u.role.left ∧ y.role.right = v.role.right := by
  rcases h with h|h
  · exact h.step.frame
  obtain ⟨a,b,c,d⟩ := h.step.frame
  exact ⟨a.symm,b.symm,c.symm,d.symm⟩

lemma Swap.bound (h : Swap E B x y u v) : u.Bounded E.N ∧ v.Bounded E.N := by
  rcases h with h|h
  · exact ⟨h.a',h.b'⟩
  exact ⟨h.a,h.b⟩

lemma LocalAt.mono (hw : LocalAt M E B S w) (h : ∀ t, S t → T t) :
    LocalAt M E B T w := by
  intro l x y r he
  obtain ⟨a,b⟩ := hw _ _ _ _ he
  exact ⟨a,fun u v hu => h _ (b u v hu)⟩

omit [Fintype Q] [Fintype R] [DecidableEq Q] in
lemma divide_pair {α : Type} {a b l r : List α} {x y : α}
    (h : a ++ b = l ++ x::y::r) :
    (∃ t, a = l ++ x::y::t ∧ r = t ++ b) ∨
    (a = l ++ [x] ∧ b = y::r) ∨
    (∃ t, b = t ++ x::y::r ∧ l = a ++ t) := by
  induction a generalizing l with
  | nil => exact .inr (.inr ⟨l,h,rfl⟩)
  | cons i a ih =>
    cases l with
    | nil =>
      cases a with
      | nil =>
        simp only [List.cons_append,List.nil_append,List.cons.injEq] at h
        exact .inr (.inl ⟨by simp [h.1],h.2⟩)
      | cons j a =>
        simp only [List.cons_append,List.nil_append,List.cons.injEq] at h
        exact .inl ⟨a,by simp [h.1,h.2.1],h.2.2.symm⟩
    | cons j l =>
      simp only [List.cons_append,List.cons.injEq] at h
      obtain ⟨rfl,h⟩ := h
      rcases ih h with ⟨t,ha,hr⟩|⟨ha,hb⟩|⟨t,hb,hl⟩
      · exact .inl ⟨t,by rw [ha];rfl,hr⟩
      · exact .inr (.inl ⟨by rw [ha];rfl,hb⟩)
      · exact .inr (.inr ⟨t,hb,by rw [hl];rfl⟩)

lemma LocalAt.append {a b : Word}
    (ha : LocalAt M E B (fun t => S (t ++ b)) a)
    (hb : LocalAt M E B (fun t => S (a ++ t)) b)
    (hc : ∀ l x y r, a = l ++ [x] → b = y::r →
      Permit M E B x y ∧ ∀ u v, Swap E B x y u v → S (l ++ u::v::r)) :
    LocalAt M E B S (a ++ b) := by
  intro l x y r he
  rcases divide_pair he with ⟨t,ha',rfl⟩|⟨ha',hb'⟩|⟨t,hb',rfl⟩
  · simpa only [List.append_assoc,List.cons_append] using ha _ _ _ _ ha'
  · exact hc _ _ _ _ ha' hb'
  · simpa only [List.append_assoc] using hb _ _ _ _ hb'

lemma LocalAt.nil : LocalAt M E B S [] := by
  intro l x y r h
  have := congrArg List.length h
  simp at this

lemma LocalAt.one (x : Letter) : LocalAt M E B S [x] := by
  intro l x y r h
  have he := congrArg List.length h
  simp only [List.length_append,List.length_cons,List.length_nil] at he
  omega

lemma Stable.inside (h : Stable M E B S) (l r : Word) :
    Stable M E B (fun t => S (l ++ t ++ r)) := by
  intro t ht a x y b he
  subst t
  have hw : S ((l++a) ++ x::y::(b++r)) := by
    simpa only [List.append_assoc,List.cons_append] using ht
  simpa only [List.append_assoc,List.cons_append] using h _ hw (l++a) x y (b++r) rfl

lemma Stable.context (h : Stable M E B S) (l r : Word) :
    Stable M E B (fun t => S (l ++ (t ++ r))) := by
  simpa only [List.append_assoc] using h.inside l r

lemma Stable.permit (h : Stable M E B S) (hw : S (l ++ x::y::r)) :
    Permit M E B x y := (h _ hw l x y r rfl).1

lemma Stable.change (h : Stable M E B S) (hw : S (l ++ x::y::r)) (he : Swap E B x y u v) :
    S (l ++ u::v::r) := (h _ hw l x y r rfl).2 u v he

lemma Stable.edge (h : Stable M E B S) (he : Edge E B x y u v) (l r : Word) :
    S (l ++ x::y::r) ↔ S (l ++ u::v::r) :=
  ⟨fun hw => h.change hw (.inl he),fun hw => h.change hw (.inr he)⟩

lemma Stable.pair (h : Stable M E B S) (hw : S (x::y::r)) : Permit M E B x y :=
  h.permit (l := []) hw

lemma Stable.segment (h : Stable M E B S) (l w r : Word) (hw : S (l ++ w ++ r)) :
    Live M E B w.length := ⟨_,h.inside l r,w,rfl,hw⟩

lemma Live.mono (h : Live M E B n) (hm : m ≤ n) : Live M E B m := by
  obtain ⟨S,hs,w,rfl,hw⟩ := h
  have t := hs.segment [] (w.take m) (w.drop m) (by simpa using hw)
  rwa [List.length_take,min_eq_left hm] at t

lemma Live.one (M : CPU Q R) (E : Env Q R) (B : ROM Q R) : Live M E B 1 := by
  refine ⟨fun w => w = [default],?_,_,rfl,rfl⟩
  rintro w rfl
  exact LocalAt.one _

lemma halt_bound (h : M.halt E.regs.q = true) (hn : Live M E B n) : n ≤ 1 := by
  obtain ⟨S,hs,w,rfl,hw⟩ := hn
  match w with
  | [] | [_] => simp
  | x::y::r =>
    have := (hs.pair hw).1
    rw [h] at this
    contradiction

lemma halt_cut (h : M.halt E.regs.q = true) (B : ROM Q R) : Cut M E B 2 :=
  ⟨Live.one _ _ _,fun hn => (by have := halt_bound h hn;omega)⟩

end PU2.Sim
