module

public import PU2.SignedMatchingLiftBlocks

@[expose] public section


/-!
# Lifting a parent state with two possible end halves

The port test is expressed with specified input and output ports. It is
unchanged by every legal move, even when the move exposes a banned pair
one position away. Open and cyclic lower witnesses use the same map.
-/
namespace PU2.MatchLift

noncomputable section
open Cell Classical

variable {X : Type}

def Run : ℕ → List (Cell X) → ℕ → Prop
  | s,[],t => s=t
  | s,x::w,t => s = enter x ∧ Run (exit x) w t

lemma run_append (u v : List (Cell X)) (s t : ℕ) :
    Run s (u++v) t ↔ ∃ p, Run s u p ∧ Run p v t := by
  induction u generalizing s with
  | nil => simp [Run]
  | cons a u ih =>
    simp only [List.cons_append,Run,ih]
    constructor
    · rintro ⟨h,p,h1,h2⟩
      exact ⟨p,⟨h,h1⟩,h2⟩
    · rintro ⟨p,⟨h,h1⟩,h2⟩
      exact ⟨h,p,h1,h2⟩

def Layout (cyc : Prop) (w : List (Cell X)) : Prop :=
  ∃ s t, Run s w t ∧ (cyc → t = s)

lemma layout_local (cyc : Prop) (l r : List (Cell X)) (x y : Cell X) :
    Layout cyc (l++x::y::r) ↔
      exit x = enter y ∧ ∃ s t, Run s l (enter x) ∧ Run (exit y) r t ∧ (cyc → t = s) := by
  simp only [Layout,run_append,Run]
  constructor
  · rintro ⟨s,t,⟨p,hp,rfl,h1,h2⟩,h3⟩
    exact ⟨h1,s,t,hp,h2,h3⟩
  · rintro ⟨h1,s,t,hp,h2,h3⟩
    exact ⟨s,t,⟨_,hp,rfl,h1,h2⟩,h3⟩

lemma layout_swap (u v : List (Cell X)) : Layout True (u++v) ↔ Layout True (v++u) := by
  have h (l r : List (Cell X)) : Layout True (l++r) → Layout True (r++l) := by
    rintro ⟨s,t,he,hst⟩
    have := hst trivial
    subst t
    obtain ⟨p,hp,hq⟩ := (run_append _ _ _ _).mp he
    exact ⟨p,p,(run_append _ _ _ _).mpr ⟨s,hq,hp⟩,fun _ => rfl⟩
  exact ⟨h _ _,h _ _⟩

lemma encode_run (w : List X) : Run 0 (encode w) 0 := by
  induction w with
  | nil => rfl
  | cons x w ih => exact ⟨rfl,rfl,ih⟩

lemma padded_run (w : List X) : Layout False (Q :: (encode w ++ [P])) :=
  ⟨1,2,⟨rfl,(run_append _ _ _ _).mpr ⟨0,encode_run w,rfl,rfl⟩⟩,fun h => h.elim⟩

def fromParent (cyc : Prop) (g : Amp X) : Amp (Cell X) :=
  fun w => if Layout cyc w then g (w.filterMap payload) else 0

lemma Sym.fromParent {g : Amp X} (hs : Sym g) : Sym (MatchLift.fromParent True g) := by
  intro a w
  have he : Layout True (a::w) ↔ Layout True (w++[a]) := layout_swap [a] w
  unfold MatchLift.fromParent
  simp only [he,List.filterMap_append]
  by_cases hw : Layout True (w++[a])
  · rw [ite_eq_left hw,ite_eq_left hw]
    have e := hs.swap ([a].filterMap payload) (w.filterMap payload)
    rw [← List.filterMap_append] at e
    exact e
  rw [ite_eq_right hw,ite_eq_right hw]

namespace Selectors

variable {K : Law X} (S : Selectors K) {g : Amp X} {cyc : Prop}

lemma port_invariant (l r : List (Cell X)) (p : Pair (Cell X)) :
    Layout cyc (l++p.1::p.2::r) ↔
      Layout cyc (l++(S.partner p).1::(S.partner p).2::r) := by
  rw [layout_local,layout_local]
  rcases p with ⟨u,v⟩
  cases u <;> cases v <;> simp [partner,enter,exit]

lemma payload_eq (hg : K.State g) (l r : List (Cell X)) (p : Pair (Cell X)) :
    g ((l++p.1::p.2::r).filterMap payload) =
      S.factor p * g ((l++(S.partner p).1::(S.partner p).2::r).filterMap payload) := by
  rcases p with ⟨u,v⟩
  cases u <;> cases v <;>
    simp [List.filterMap_append,List.filterMap_cons,payload,partner,factor]
  rename_i x a y b
  have ht : (S.table (a ^^ b)).law.State g :=
    fun u v => (S.spec _).mp (hg u v) _
  exact Matching.State_eq ht (x,y) _ _

lemma from_parent_state (hg : K.State g) (cyc : Prop) :
    S.blocks.law.State (fromParent cyc g) := by
  intro l r
  constructor
  · rintro ⟨u,v⟩ hb
    change fromParent cyc g (l++u::v::r) = 0
    unfold fromParent
    split
    · next h =>
      have hp := ((layout_local _ _ _ _ _).mp h).1
      change bad (K := K) (u,v) at hb
      cases u <;> cases v <;> try exact (hb hp).elim
      rename_i x a y b
      simp only [List.filterMap_append,List.filterMap_cons,payload]
      exact hb _ (hg (l.filterMap payload) (r.filterMap payload))
    · rfl
  · intro p _
    change fromParent cyc g (l++p.1::p.2::r) =
      S.factor p * fromParent cyc g (l++(S.partner p).1::(S.partner p).2::r)
    simp only [fromParent,S.port_invariant l r p]
    split
    · exact S.payload_eq hg _ _ _
    · rw [mul_zero]

lemma lift_live {n : ℕ} (h : K.Live n) : S.blocks.law.Live (2*n+2) := by
  obtain ⟨g,hg,w,rfl,hn⟩ := h
  refine ⟨_,S.from_parent_state hg False,Q::(encode w++[P]),by simp,?_⟩
  rw [fromParent,ite_eq_left (padded_run w)]
  simpa [List.filterMap_cons,payload] using hn

lemma lift_ring {n : ℕ} (hp : K.Positive) (h : K.Cyclic n) :
    S.blocks.law.Cyclic (2*n) := by
  obtain ⟨g,hg,hs,w,rfl,hn⟩ := h.symmetric hp
  have he : Layout True (encode w) := ⟨0,0,encode_run w,fun _ => rfl⟩
  refine ⟨_,(S.from_parent_state hg True).ring_of_sym hs.fromParent,encode w,encode_length w,?_⟩
  rwa [fromParent,ite_eq_left he,encode_payload]

end Selectors

end

end PU2.MatchLift
