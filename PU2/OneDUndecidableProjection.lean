module

public import PU2.OneDUndecidableExecution

@[expose] public section


/-!
# Projecting a normalized interval to the next level

Unused tail digits can be different in every block. The projected support
quantifies over those tails. When following an equation in reverse, we
copy exactly the given tails onto its source encoding.
-/
namespace PU2.Sim
open Register

inductive Homes (N : ℕ) : Word → Prop where
  | nil : Homes N []
  | cons {g : Track} {w : Word} (hg : g.Fits N) (hw : Homes N w) :
      Homes N (canon g ++ w)

inductive Codes (N : ℕ) : Word → Word → Prop where
  | nil : Codes N [] []
  | cons {x l g w} (hg : Track.Fits N g) (hx : Rep N g x) (h : Codes N l w) :
      Codes N (x::l) (canon g ++ w)

def project (N : ℕ) (S : Language) : Language :=
  fun l => ∃ w, Codes N l w ∧ S w

variable {N : ℕ} {w v a l r : Word} {g k : Track} {x y u z : Letter}

lemma Homes.one (hg : g.Fits N) : Homes N (canon g) := by
  simpa using Homes.cons hg Homes.nil

lemma Homes.append (h : Homes N w) (k : Homes N v) : Homes N (w ++ v) := by
  induction h with
  | nil => exact k
  | cons hg _ ih => rw [List.append_assoc];exact .cons hg ih

lemma Homes.two (hg : g.Fits N) (hk : k.Fits N) : Homes N (canon g ++ canon k) :=
  .cons hg (.one hk)

lemma Homes.split (h : Homes N w) (hw : 0 < w.length) :
    ∃ (g : Track) (v : Word), g.Fits N ∧ Homes N v ∧ w = canon g ++ v := by
  cases h with
  | nil => simp at hw
  | cons hg h => exact ⟨_,_,hg,h,rfl⟩

lemma Codes.length (h : Codes N a w) : w.length = 64 * a.length := by
  induction h with
  | nil => simp
  | cons _ _ _ ih => simp [ih,Nat.mul_add,Nat.add_comm]

lemma Codes.append (h : Codes N a w) (k : Codes N l v) : Codes N (a ++ l) (w ++ v) := by
  induction h with
  | nil => exact k
  | cons hg hx _ ih =>
    rw [List.cons_append,List.append_assoc];exact .cons hg hx ih

lemma Codes.divide (h : Codes N (l ++ r) w) : ∃ a b, Codes N l a ∧ Codes N r b ∧ w=a++b := by
  induction l generalizing w with
  | nil => exact ⟨[],w,.nil,h,rfl⟩
  | cons x l ih =>
    rw [List.cons_append] at h
    cases h with
    | cons hg hx hr =>
      obtain ⟨a,b,ha,hb,rfl⟩ := ih hr
      exact ⟨_,b,.cons hg hx ha,hb,by rw [List.append_assoc]⟩

lemma Codes.pair (hg : g.Fits N) (hk : k.Fits N) (hx : Rep N g x) (hy : Rep N k y) :
    Codes N [x,y] (canon g ++ canon k) := by
  simpa using Codes.cons hg hx (Codes.cons hk hy Codes.nil)

lemma Codes.around (ha : Codes N l a) (hb : Codes N r v)
    (hg : g.Fits N) (hk : k.Fits N) (hx : Rep N g x) (hy : Rep N k y) :
    Codes N (l ++ x::y::r) (a ++ (canon g ++ canon k) ++ v) := by
  simpa using (ha.append (Codes.pair hg hk hx hy)).append hb

variable {Q R : Type} [Fintype Q] [Fintype R] [DecidableEq Q]
  {M : CPU Q R} {E : Env Q R} {B : ROM Q R} {S : Language}

namespace Stable

variable (h : Stable M E B S) (V : Verifier M B) (hv : Valid E B)
include h V hv

lemma exchange (hg : g.Fits E.N) (hk : k.Fits E.N) (hx : Rep E.N g x) (hy : Rep E.N k y)
    (hw : S (canon g ++ canon k)) (he : Swap (E.up M) B x y u z) :
    ∃ (g' k' : Track), g'.Fits E.N ∧ k'.Fits E.N ∧ Rep E.N g' u ∧ Rep E.N k' z ∧
      S (canon g' ++ canon k') := by
  let a := substitute E.N u g
  let b := substitute E.N z k
  have ha : a.Fits E.N := hg.substitute hv.size _
  have hb : b.Fits E.N := hk.substitute hv.size _
  have hu : Rep E.N a u := Rep.substitute he.bound.1 _
  have hz : Rep E.N b z := Rep.substitute he.bound.2 _
  have eg : Parallel g a := substitute_parallel _ _ _
  have ek : Parallel k b := substitute_parallel _ _ _
  refine ⟨a,b,ha,hb,hu,hz,?_⟩
  rcases he with he|he
  · exact (h.parent V hv he hg hk hx hy hu hz eg ek).mp hw
  exact (h.parent V hv he ha hb hu hz hx hy eg.symm ek.symm).mpr hw

/-- The projected support inherits every equation, including the reverse
of an instruction which jumps into a banned state. -/
lemma project : Stable M (E.up M) B (Sim.project E.N S) := by
  rintro _ ⟨w,hw,hs⟩ l x y r rfl
  obtain ⟨a,b,ha,hb,rfl⟩ := hw.divide
  cases hb with
  | @cons _ _ g _ hg hx hrest =>
    cases hrest with
    | @cons _ _ k d hk hy hd =>
      have h' := h.inside a d
      have hs' : S (a ++ (canon g ++ canon k) ++ d) := by simpa using hs
      obtain ⟨x',y',hx',hy',hp⟩ := h'.decode V hv hg hk hs'
      obtain rfl := hx.unique hx'
      obtain rfl := hy.unique hy'
      refine ⟨hp,?_⟩
      intro u z hswap
      obtain ⟨g',k',hg',hk',hu,hz,hnew⟩ := h'.exchange V hv hg hk hx hy hs' hswap
      exact ⟨_,ha.around hd hg' hk' hu hz,hnew⟩

lemma read_homes (hh : Homes E.N w) (hs : S w) (hl : 128 ≤ w.length) :
    ∃ l, Codes E.N l w := by
  induction hh generalizing S with
  | nil => simp at hl
  | @cons g t hg hh ih =>
    simp only [List.length_append,canon_length] at hl
    obtain ⟨k,r,hk,hr,ht⟩ := hh.split (by omega)
    have hw : S ((canon g ++ canon k) ++ r) := by simpa [ht] using hs
    obtain ⟨x,y,hx,hy,_⟩ := (h.right r).decode V hv hg hk hw
    by_cases he : t.length < 128
    · have hr0 : r = [] := by
        cases hr with
        | nil => rfl
        | cons =>
          simp only [ht,List.length_append,canon_length] at he
          omega
      rw [ht,hr0,List.append_nil]
      exact ⟨_,Codes.pair hg hk hx hy⟩
    obtain ⟨l,ec⟩ := ih (h.left (canon g)) hs (by omega)
    exact ⟨_,.cons hg hx ec⟩

theorem project_live (hh : Homes E.N w) (hs : S w) (hl : 128 ≤ w.length)
    {n : ℕ} (hn : 64*n ≤ w.length) : Live M (E.up M) B n := by
  obtain ⟨l,ec⟩ := h.read_homes V hv hh hs hl
  have hv' : Live M (E.up M) B l.length :=
    ⟨_,h.project V hv,l,rfl,w,ec,hs⟩
  exact hv'.mono (by have := ec.length;omega)

end Stable
end PU2.Sim
