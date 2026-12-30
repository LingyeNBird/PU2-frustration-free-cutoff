module

public import PU2.OneDUndecidableSupport
public import Mathlib.Data.List.OfFn

@[expose] public section


/-!
# Internal and external bonds of a block

A block is a length-64 vector. Internal changes are two coordinate
updates. A change at a seam updates the last and first coordinates.
These lemmas connect both descriptions to contextual word equations.
-/
namespace PU2.Sim
open Function Register

abbrev Board := Site → Cell
abbrev Strip := Site → Letter

def block (F : Strip) : Word := List.ofFn F

@[simp] lemma block_length (F : Strip) : (block F).length = 64 := List.length_ofFn

lemma block_get (F : Strip) (i : Site) :
    (block F)[i.val]'(by simp) = F i := by simp only [block,List.getElem_ofFn]

lemma at_split {F : Strip} {l r : Word} {x : Letter} (e : block F = l ++ x::r)
    {i : Site} (hi : l.length = i.val) :
    F i = x ∧ ∀ u, block (update F i u) = l ++ u::r := by
  constructor
  · rw [← block_get F i]
    simp [e,← hi]
  intro u
  apply List.ext_getElem
  · have := congrArg List.length e
    simpa using this
  intro j hj hk
  have hj' : j < 64 := by simpa using hj
  let a : Site := ⟨j,hj'⟩
  refine (block_get (update F i u) a).trans ?_
  by_cases h : a=i
  · have hji : j = i.val := congrArg Fin.val h
    simp [h,hji,← hi]
  rw [update_of_ne h,← block_get F a]
  have hn : j ≠ l.length := by
    intro he
    apply h
    exact Fin.ext (he.trans hi)
  change (block F)[j]'(by simpa using hj') = _
  simp only [e]
  by_cases hl : j < l.length
  · simp [hl]
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (by omega : l.length+1 ≤ j)
  have hs : j-l.length = a+1 := by omega
  simp [List.getElem_append,hl,hs]

def patch (F : Strip) (i j : Site) (u v : Letter) := update (update F i u) j v

lemma patch_split {F : Strip} {l r : Word} {x y : Letter} (e : block F = l ++ x::y::r)
    {i j : Site} (hi : l.length = i.val) (ha : Adj i j) :
    F i = x ∧ F j = y ∧ ∀ u v, block (patch F i j u v) = l ++ u::v::r := by
  obtain ⟨hx,h⟩ := at_split e hi
  have hj (z : Letter) : (l ++ [z]).length = j.val := by simp [hi,← show i.val+1=j.val from ha]
  refine ⟨hx,(at_split (r := r) (l := l++[x]) (x := y) (F := F)
    (by simpa using e) (hj x)).1,?_⟩
  intro u v
  have he : block (update F i u) = (l ++ [u]) ++ y::r := by simpa using h u
  simpa [patch] using (at_split he (hj u)).2 v

lemma list_focus (w : Word) (i : ℕ) (hi : i < w.length) :
    ∃ l x r, w = l ++ x::r ∧ l.length = i := by
  induction w generalizing i with
  | nil => simp at hi
  | cons z w ih =>
    cases i with
    | zero => exact ⟨[],z,w,rfl,rfl⟩
    | succ i =>
      obtain ⟨l,x,r,e,h⟩ := ih i (by simpa using hi)
      exact ⟨z::l,x,r,by rw [e];rfl,by simp [h]⟩

lemma bond_split (F : Strip) {i j : Site} (ha : Adj i j) :
    ∃ l r, block F = l ++ F i::F j::r ∧ l.length = i.val := by
  obtain ⟨l,x,r,e,h⟩ := list_focus (block F) i.val (by simp)
  cases r with
  | nil =>
    have he := congrArg List.length e
    simp only [block_length,List.length_append,List.length_cons,List.length_nil] at he
    unfold Adj at ha;omega
  | cons y r =>
    obtain ⟨rfl,rfl,_⟩ := patch_split e h ha
    exact ⟨l,r,e,h⟩

lemma join_split (F G : Strip) :
    ∃ l r, block F = l ++ [F 63] ∧ block G = G 0::r := by
  obtain ⟨l,x,t,e,h⟩ := list_focus (block F) 63 (by simp)
  obtain ⟨s,y,r,f,k⟩ := list_focus (block G) 0 (by simp)
  have ht := congrArg List.length e
  simp only [block_length,List.length_append,List.length_cons] at ht
  have ht' : t = [] := List.length_eq_zero_iff.mp (by omega)
  have hs : s = [] := List.length_eq_zero_iff.mp k
  subst t s
  have hx := (at_split e (i := 63) h).1
  have hy := (at_split f (i := 0) k).1
  exact ⟨l,r,by rw [hx,e],by rw [hy];exact f⟩

lemma update_end {F : Strip} {l : Word} {x : Letter} (h : block F = l ++ [x]) :
    F 63 = x ∧ ∀ u, block (update F 63 u) = l ++ [u] := by
  apply at_split h
  have he := congrArg List.length h
  simp at he
  change _ = 63
  omega

lemma update_start {F : Strip} {r : Word} {y : Letter} (h : block F = y::r) :
    F 0 = y ∧ ∀ v, block (update F 0 v) = v::r := at_split (l := []) h rfl

variable {Q R : Type} [Fintype Q] [Fintype R] [DecidableEq Q]
variable {M : CPU Q R} {E : Env Q R} {B : ROM Q R} {S : Language}
  {F G : Strip} {i j : Site} {u v : Letter}

lemma LocalAt.block (h : ∀ i j, Adj i j →
    Permit M E B (F i) (F j) ∧
      ∀ u v, Swap E B (F i) (F j) u v → S (Sim.block (patch F i j u v))) :
    LocalAt M E B S (Sim.block F) := by
  intro l x y r e
  have he := congrArg List.length e
  simp only [block_length,List.length_append,List.length_cons] at he
  let i : Site := ⟨l.length,by omega⟩
  let j : Site := ⟨l.length+1,by omega⟩
  have ha : Adj i j := rfl
  obtain ⟨rfl,rfl,hp⟩ := patch_split e rfl ha
  simpa only [hp] using h i j ha

lemma LocalAt.bond
    (ha : LocalAt M E B (fun t => S (t ++ Sim.block G)) (Sim.block F))
    (hb : LocalAt M E B (fun t => S (Sim.block F ++ t)) (Sim.block G))
    (hc : Permit M E B (F 63) (G 0) ∧ ∀ u v, Swap E B (F 63) (G 0) u v →
      S (Sim.block (update F 63 u) ++ Sim.block (update G 0 v))) :
    LocalAt M E B S (Sim.block F ++ Sim.block G) := by
  apply LocalAt.append ha hb
  intro l x y r a b
  obtain ⟨rfl,hx⟩ := update_end a
  obtain ⟨rfl,hy⟩ := update_start b
  simpa only [hx,hy,List.append_assoc,List.singleton_append] using hc

lemma Stable.patch (h : Stable M E B S) (ha : Adj i j) (he : Edge E B (F i) (F j) u v) :
    S (block F) ↔ S (block (Sim.patch F i j u v)) := by
  obtain ⟨l,r,e,hl⟩ := bond_split F ha
  rw [(patch_split e hl ha).2.2,e]
  exact h.edge he l r

lemma Stable.bond (h : Stable M E B S) (he : Edge E B (F 63) (G 0) u v) :
    S (block F ++ block G) ↔ S (block (update F 63 u) ++ block (update G 0 v)) := by
  obtain ⟨l,r,a,b⟩ := join_split F G
  rw [(update_end a).2,(update_start b).2,a,b]
  simpa using h.edge he l r

lemma Stable.internal (h : Stable M E B S) (hw : S (block F)) (ha : Adj i j) :
    Permit M E B (F i) (F j) := by
  obtain ⟨l,r,e,_⟩ := bond_split F ha
  exact (h _ hw l _ _ r e).1

lemma Stable.across (h : Stable M E B S) (hw : S (block F ++ block G)) :
    Permit M E B (F 63) (G 0) := by
  obtain ⟨l,r,a,b⟩ := join_split F G
  exact (h _ hw l _ _ r (by simp [a,b])).1

end PU2.Sim
