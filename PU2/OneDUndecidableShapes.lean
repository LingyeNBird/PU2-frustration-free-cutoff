module

public import PU2.OneDUndecidableExecution

@[expose] public section


/-!
# Parsing arbitrary intervals

Address progression fixes the block boundaries. The port graph forces
one of five forms on every complete block, independently of its contents.
-/
namespace PU2.Sim
open Register

variable {i j : Site} {F : Strip} {m : Mode} {x y : Letter}

def Head (k : Role) := ∃ m : Mode, k = m.flag

lemma left_forces (k : Role) (m : Mode) (h : k.left = m.flag.right) : k=m.after := by
  cases m with
  | ready => cases k <;> first | rfl | contradiction
  | work b => cases b <;> cases k <;> first | rfl | contradiction

lemma right_forces (k : Role) (m : Mode) (h : k.right = m.flag.left) : k=m.before := by
  cases m with
  | ready => cases k <;> first | rfl | contradiction
  | work b => cases b <;> cases k <;> first | rfl | contradiction

lemma nohead (k : Role) (h : ¬ Head k) : k.left = k.right ∧ ¬ k.active := by
  cases k with
  | h => exact False.elim (h ⟨.ready,rfl⟩)
  | a => exact False.elim (h ⟨.work false,rfl⟩)
  | r => exact False.elim (h ⟨.work true,rfl⟩)
  | _ => simp [Role.left,Role.right,Role.active]

lemma loop_unique (s k : Role) (a : s.left=s.right) (b : k.left=k.right)
    (e : s.right=k.left) : s=k := by
  cases s <;> cases k <;> first | rfl | contradiction

lemma backward {P : Site → Prop} (hz : P 63)
    (hs : ∀ i j, Adj i j → P j → P i) (k : Site) : P k := by
  by_cases e : k.val = 63
  · rw [show k=63 from Fin.ext e];exact hz
  have hj : k.val + 1 < 64 := by omega
  exact hs k ⟨_,hj⟩ rfl (backward hz hs ⟨_,hj⟩)
termination_by 63-k.val
decreasing_by omega

structure Full (F : Strip) : Prop where
  addr : ∀ j, (F j).j=j
  sane : ∀ j, Sane (F j)
  glue : ∀ i j, Adj i j → (F i).role.right = (F j).role.left

def board (F : Strip) : Board := fun j => (F j).z

inductive Form (F : Strip) : Prop where
  | uniform (k : Role) (h : PlainRole k) (e : F = flat k (board F))
  | marked (m : Mode) (i : Site) (h : m.Uses (F i).c) (e : F = mark m i (F i).c (board F))

namespace Full

variable (h : Full F)
include h

lemma plain_at {k : Role} (a : (F i).role = k) (nk : ¬ k.active) :
    F i = plain i k (board F i) := by
  have he := (h.sane i).1 (a ▸ nk)
  unfold plain board
  rw [← a,← he]
  exact (show F i = ⟨(F i).j,(F i).role,(F i).z,(F i).c⟩ from rfl).trans
    (by rw [h.addr])

lemma before (a : (F i).role = m.flag) :
    ∀ j : Site, j.val < i.val → (F j).role = m.before := by
  apply backward
  · change 63 < i.val → _
    omega
  intro k l hkl ih hk
  apply right_forces
  rw [h.glue k l hkl]
  by_cases e : l=i
  · subst l;rw [a]
  have he : l.val ≠ i.val := fun hh => e (Fin.ext hh)
  unfold Adj at hkl
  rw [ih (by omega),m.glue.2.1]

lemma after (a : (F i).role = m.flag) :
    ∀ j : Site, i.val < j.val → (F j).role = m.after := by
  apply adj_induction
  · change i.val < 0 → _
    omega
  intro k l hkl ih hl
  apply left_forces
  rw [← h.glue k l hkl]
  by_cases e : k=i
  · subst k;rw [a]
  have he : k.val ≠ i.val := fun hh => e (Fin.ext hh)
  unfold Adj at hkl
  rw [ih (by omega),m.glue.2.2.2]

lemma marked (a : (F i).role = m.flag) : Form F := by
  refine .marked m i ?_ ?_
  · intro he
    exact (h.sane i).1 (by rw [a,he];simp [Mode.flag,Role.active])
  funext j
  rcases lt_trichotomy j.val i.val with he|he|he
  · rw [mark_pre he]
    exact h.plain_at (h.before a j he) m.blank.1
  · obtain rfl := Fin.ext he
    rw [mark_at,← a]
    unfold board
    exact (show F _ = ⟨(F j).j,(F j).role,(F j).z,(F j).c⟩ from rfl).trans
      (by rw [h.addr])
  rw [mark_post he]
  exact h.plain_at (h.after a j he) m.blank.2.1

theorem classify : Form F := by
  by_cases he : ∃ i, Head (F i).role
  · obtain ⟨i,m,hm⟩ := he;exact h.marked hm
  have hp (j : Site) := nohead _ (show ¬ Head (F j).role from fun hh => he ⟨_,hh⟩)
  have eq : ∀ j, (F j).role = (F 0).role := by
    apply adj_induction (P := fun j => (F j).role = (F 0).role) rfl
    intro k l hk ih
    exact (loop_unique _ _ (hp k).1 (hp l).1 (h.glue _ _ hk)).symm.trans ih
  have hd := (h.sane 0).2.1 (h.addr 0)
  have hu := (h.sane 63).2.2 (h.addr 63)
  rw [eq 63] at hu
  have h0 := (hp 0).1
  have hq : PlainRole (F 0).role := by
    generalize (F 0).role = s at hd hu h0 ⊢
    cases s <;> first | exact .inl rfl | exact .inr rfl | contradiction
  exact .uniform _ hq (funext fun j => h.plain_at (eq j) (hp 0).2)

end Full

def Initial (j : Site) (w : Word) := ∀ x r, w = x::r → x.j = j

lemma shape_addr (s : Shape x y) (h : x.j.val ≠ 63) : Adj x.j y.j := by
  rcases s with ⟨h,_⟩|⟨e,_⟩
  · exact h
  exact False.elim (h (congrArg Fin.val e))

lemma shape_join (s : Shape x y) (h : x.j=63) :
    y.j=0 ∧ join x.role.right y.role.left := by
  rcases s with ⟨a,_⟩|⟨_,s⟩
  · rw [h] at a;unfold Adj at a;change 63+1=y.j.val at a;omega
  exact s

variable {Q R : Type} [Fintype Q] [Fintype R] [DecidableEq Q]
  {M : CPU Q R} {E : Env Q R} {B : ROM Q R} {S : Language} {w : Word}

namespace Stable

variable (h : Stable M E B S)
include h

lemma full (hs : S (block F)) (ha : (F 0).j=0) : Full F := by
  have hs' (i j) (a : Adj i j) := (h.internal hs a).2.2.2.2.2.1
  have addr : ∀ i, (F i).j=i := by
    apply adj_induction (P := fun j => (F j).j=j) ha
    intro k l hk ih
    have hh := hs' k l hk
    have he : (F k).j.val ≠ 63 := by rw [ih];unfold Adj at hk;omega
    have hv := shape_addr hh he
    rw [ih] at hv
    exact Fin.ext (hv.symm.trans hk)
  refine ⟨addr,fun i => (h.site hs i).sane,?_⟩
  intro i j a
  rcases hs' i j a with ⟨_,e⟩|⟨e,_⟩
  · exact e
  rw [addr] at e
  subst i;unfold Adj at a;change 63+1=j.val at a;omega

lemma align_aux (hw : S w) (hl : 64 ≤ w.length) :
    ∃ l r, w = l ++ r ∧ l.length ≤ 63 ∧ Initial 0 r := by
  match w with
  | [] => simp at hl
  | x::r =>
    suffices ∀ (s : Word) (x : Letter) (S : Language), Stable M E B S →
        S (x::s) → 64 ≤ (x::s).length + x.j.val →
        ∃ a t, x::s = a ++ t ∧ a.length + x.j.val ≤ 64 ∧ Initial 0 t ∧
          (x.j.val = 0 → a=[]) by
      obtain ⟨a,t,e,ha,hi,h0⟩ := this r x S h hw (by omega)
      refine ⟨a,t,e,?_,hi⟩
      by_cases hx : x.j.val=0
      · simp [h0 hx]
      omega
    intro s
    induction s with
    | nil =>
      intro x S _ _ hlen
      simp only [List.length_cons,List.length_nil] at hlen
      exact ⟨[x],[],rfl,by simp;omega,by simp [Initial],by omega⟩
    | cons y s ih =>
      intro x S hS hxy hlen
      by_cases hx : x.j.val=0
      · exact ⟨[],_,rfl,by simp [hx],by simpa [Initial] using (show x.j=0 from Fin.ext hx),
          fun _ => rfl⟩
      have sh := (hS.pair hxy).2.2.2.2.2.1
      by_cases e : x.j=63
      · have hj := (shape_join sh e).1
        exact ⟨[x],y::s,rfl,by simp [e],by simp [Initial,hj],by simp [e]⟩
      have he := shape_addr sh (fun ha => e (Fin.ext ha))
      unfold Adj at he
      simp only [List.length_cons] at hlen
      obtain ⟨a,t,eq,ha,ht,_⟩ := ih y _ (hS.left [x]) hxy (by simp only [List.length_cons];omega)
      exact ⟨x::a,t,by rw [eq];rfl,by simp only [List.length_cons];omega,ht,
        fun e => False.elim (hx e)⟩

end Stable
end PU2.Sim
