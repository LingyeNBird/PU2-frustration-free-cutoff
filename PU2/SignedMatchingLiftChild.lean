module

public import PU2.SignedMatchingLiftInterference
public import PU2.SignedMatchingLiftCyclic

@[expose] public section


/-!
# The sectors with zero or one auxiliary letter

Deleting the auxiliary letter gives a lower witness for any matching.
For the signed variant we can read a fixed choice of bits on the way
back. Below degree four the use of interference is not needed for these
lower witnesses.
-/
namespace PU2.MatchLift

noncomputable section

open Letter

variable {X : Type}

def expand (g : Amp X) (w : List (Letter X)) : ℂ :=
  if weight w ≤ 1 then g (w.filterMap keep) else 0

def flat (w : List X) : List (Letter X) := w.map (fun x => V x false)

@[simp] lemma flat_length (w : List X) : (flat w).length = w.length := List.length_map _

@[simp] lemma flat_keep (w : List X) : (flat w).filterMap keep = w := by
  induction w with
  | nil => rfl
  | cons x w ih => simp [flat,keep] at ih ⊢;exact ih

@[simp] lemma flat_weight (w : List X) : weight (flat w) = 0 := by
  induction w with
  | nil => rfl
  | cons x w ih => simp [flat,count] at ih ⊢;exact ih

@[simp] lemma flat_expand (g : Amp X) (w : List X) : expand g (flat w) = g w := by
  simp [expand]

lemma Sym.expand {g : Amp X} (hs : Sym g) : Sym (MatchLift.expand g) := by
  intro a w
  have hw : weight (a::w) = weight (w++[a]) := by simp [add_comm]
  rw [MatchLift.expand,MatchLift.expand,hw,List.filterMap_append]
  cases a <;> simp [List.filterMap_cons,keep,hs _ _]

namespace Matching

variable {M : Matching X} {c : Fin 3} {b : Bool} {n m : ℕ} {g : Amp X}

lemma expand_state (hg : M.law.State g) : M.Working c b (expand g) := by
  rw [Working,child_state]
  refine ⟨?_,?_,?_,?_⟩
  · intro l r x y a d h
    have he := (hg (l.filterMap keep) (r.filterMap keep)).2 (x,y) h
    simp only [expand,weight_append,weight_cons,count,zero_add,List.filterMap_append,
      List.filterMap_cons,keep] at *
    split
    · exact he
    · rw [mul_zero]
  · intro l r x y a d h
    have he := (hg (l.filterMap keep) (r.filterMap keep)).1 (x,y) h
    have hp : ¬weight l + (1+(1+weight r)) ≤ 1 := by omega
    simp [expand,count,hp,keep,he]
  · intro l r t x y a d
    simp [expand,count,List.filterMap_cons,keep]
  · intro l r t s x y a d _
    have hp : ¬weight l + (1+(1+weight r)) ≤ 1 := by omega
    simp only [expand,weight_append,weight_cons,count,ite_eq_right hp,mul_zero]

lemma live_flat (c : Fin 3) (b : Bool) (hg : M.law.Live n) : (M.child c b).law.Live n := by
  obtain ⟨f,hf,w,hw,hn⟩ := hg
  exact ⟨_,expand_state hf,flat w,by rwa [flat_length],by rwa [flat_expand]⟩

lemma live_aux [Nonempty X] (c : Fin 3) (b : Bool) (hg : M.law.Live n) :
    (M.child c b).law.Live (n+1) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨f,hf,w,hw,hn⟩ := hg
  exact ⟨_,expand_state hf,W 0 x false :: flat w,by simp [hw],
    by simpa [expand,List.filterMap_cons,keep,count] using hn⟩

lemma cyclic_flat (c : Fin 3) (b : Bool) (hp : M.Positive) (hg : M.law.Cyclic n) :
    (M.child c b).law.Cyclic n := by
  obtain ⟨f,hf,hs,w,hw,hn⟩ := hg.symmetric hp.law_pos
  exact ⟨_,(expand_state hf).ring_of_sym hs.expand,flat w,by rwa [flat_length],by rwa [flat_expand]⟩

lemma cyclic_aux [Nonempty X] (c : Fin 3) (b : Bool) (hp : M.Positive)
    (hg : M.law.Cyclic n) : (M.child c b).law.Cyclic (n+1) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨f,hf,hs,w,hw,hn⟩ := hg.symmetric hp.law_pos
  exact ⟨_,(expand_state hf).ring_of_sym hs.expand,W 0 x false :: flat w,by simp [hw],
    by simpa [expand,List.filterMap_cons,keep,count] using hn⟩

variable {f : Amp (Letter X)} (hf : M.Working c b f)

include hf in
lemma created_zero (hc : c ≠ 0) (l r : List (Letter X)) (x y : X) (a d : Bool)
    (hp : M.ban (x,y)) (hn : 2 ≤ l.length + r.length) :
    f (l ++ V x a :: V y d :: r) = 0 := by
  rw [((M.child_state c b f).mp hf).2.1 l r x y a d hp]
  apply vanish hf hc <;> simp [count] <;> omega

end Matching

/-! ## Reading a fixed sheet in the signed variant -/

def paint (s : ℕ → Bool) (i : ℕ) : List X → List (Letter X)
  | [] => []
  | x::w => V x (s i) :: paint s (i+1) w

@[simp] lemma paint_length (s : ℕ → Bool) (i : ℕ) (w : List X) :
    (paint s i w).length = w.length := by
  induction w generalizing i <;> simp [paint, *]

lemma paint_append (s : ℕ → Bool) (i : ℕ) (u v : List X) :
    paint s i (u++v) = paint s i u ++ paint s (i+u.length) v := by
  induction u generalizing i with
  | nil => simp [paint]
  | cons x u ih =>
    simp only [List.cons_append,paint,ih,List.length_cons]
    rw [show i+1+u.length=i+(u.length+1) by omega]

lemma paint_bits (u : List (Bit X)) : ∃ s, paint s 0 (u.map Prod.fst) = u.map phys := by
  induction u with
  | nil => exact ⟨fun _ => false,rfl⟩
  | cons p u ih =>
    obtain ⟨s,hs⟩ := ih
    let z : ℕ → Bool := fun i => if i=0 then p.2 else s (i-1)
    have he (w : List X) (i : ℕ) : paint z (i+1) w = paint s i w := by
      induction w generalizing i with
      | nil => rfl
      | cons x w ih => rw [paint,paint,ih];simp [z]
    exact ⟨z,by rw [List.map_cons,paint,he,hs];rfl⟩

namespace Matching

variable {M : Matching X} {c : Fin 3} {f : Amp (Letter X)} {n m : ℕ}

lemma painted (hf : M.Working c false f) (hc : c ≠ 0) (s : ℕ → Bool)
    (v : List (Letter X)) (hn : 4 ≤ m + v.length) :
    M.law.State (fun w => if w.length = m then f (paint s 0 w ++ v) else 0) := by
  intro l r
  by_cases he : l.length+(r.length+1+1)=m
  · let u := paint s 0 l
    let w := paint s (l.length+1+1) r ++ v
    have hv : 2 ≤ u.length + w.length := by
      simp only [u,w,List.length_append,paint_length];omega
    simp only [List.length_append,List.length_cons,ite_eq_left he,paint_append,paint,
      zero_add,List.append_assoc,List.cons_append]
    constructor
    · rintro ⟨x,y⟩ hp
      exact created_zero hf hc u w x y _ _ hp hv
    · rintro ⟨x,y⟩ hp
      by_cases ht : M.mate (x,y) = (x,y)
      · rw [ht,M.fixed _ ht,one_mul]
      have hh := ((M.child_state c false f).mp hf).1 u w x y (s l.length) (s (l.length+1)) hp
      simpa [toggle,ht,u,w] using hh
  · simp only [List.length_append,List.length_cons,ite_eq_right he]
    exact M.law.zero

theorem signed_upper (hc : c ≠ 0) (hn : 4 ≤ n) (h : (M.child c false).law.Live n) :
    M.law.Live (n-1) := by
  obtain ⟨f,hf,w,hw,hnz⟩ := h
  obtain ⟨u,v,he,hl,_,hw'⟩ := collect hf w
  have hwt : weight w < 2 := lt_of_not_ge (fun ha => hnz (vanish hf hc w (by omega) ha))
  obtain ⟨s,hs⟩ := paint_bits u
  have hm : 4 ≤ u.length + (v.map aux).length := by simp only [List.length_map];omega
  have hu : M.law.Live u.length := by
    refine ⟨_,painted hf hc s _ hm,u.map Prod.fst,List.length_map _,?_⟩
    rw [List.length_map,ite_eq_left rfl,hs,← he]
    exact hnz
  exact hu.mono (by omega)

end Matching

end

end PU2.MatchLift
