module

public import PU2.OneDUndecidableInstructions
public import Mathlib.Data.Fintype.Pi

@[expose] public section


/-!
# A finite, self-inspecting ROM assembler

The semantic parameters include the eventual ROM. Compiling a test of a
ROM field does not require evaluating the field or guessing the final size.
Compilation is correct in every extension of the current image.
-/
namespace PU2.Sim
open Function Register
noncomputable section

variable {Q R : Type} [Fintype Q] [Fintype R]

structure Request (Q R : Type) (n : ℕ) where
  first : Slot
  second : Slot
  op : Test Q R
  key : Fin n
  deriving Fintype, DecidableEq

abbrev Query (Q R : Type) [Fintype Q] [Fintype R] := Request Q R (limit Q R)

inductive Verdict where
  | reject | keep | commit
  deriving Fintype, DecidableEq

def saveList (l : List Pos) (t : Tape) : Tape := match l with
  | [] => t
  | p::l => saveList l (t.write p (t p).p)

lemma saveList_apply (l : List Pos) (t : Tape) (i : Pos) :
    saveList l t i = if i ∈ l then ⟨(t i).p,(t i).p⟩ else t i := by
  induction l generalizing t with
  | nil => simp [saveList]
  | cons a l ih =>
    rw [saveList,ih]
    by_cases e : i=a
    · subst i
      simp [Tape.write]
    simp [Tape.write,e]

def payload : List Pos := Finset.toList (Finset.univ.filter fun i : Pos => i.2.val < 10)

def commit (t : Tape) := saveList payload t

lemma commit_apply (t : Tape) (i : Pos) :
    commit t i = if i.2.val < 10 then ⟨(t i).p,(t i).p⟩ else t i := by
  simp [commit,saveList_apply,payload]

def Verdict.out (t : Tape) : Verdict → Option Tape
  | .reject => none
  | .keep => some t
  | .commit => some (Sim.commit t)

namespace ROM

def blank : ROM Q R := ⟨0,fun _ => dead⟩

def push (A : ROM Q R) (l : Line Q R) : ROM Q R :=
  ⟨A.root + 1,update A.line (A.root+1) l⟩

structure Loaded (A : ROM Q R) : Prop where
  safe : A.Safe
  tail : ∀ i, A.root < i → A.line i = dead
  small : ∀ i, (A.line i).key < limit Q R

structure Ext (A B : ROM Q R) : Prop where
  le : A.root ≤ B.root
  agree : ∀ i, i ≤ A.root → B.line i = A.line i

variable {A B C : ROM Q R} {l : Line Q R}

lemma blank_loaded : (blank : ROM Q R).Loaded where
  safe _ := .inl rfl
  tail _ _ := rfl
  small _ := lt_of_lt_of_le (by decide : 0 < 129) (limit_large _ _)

lemma Loaded.push (ha : A.Loaded) (hl : l.Back (A.root+1)) (hs : l.key < limit Q R) :
    (A.push l).Loaded := by
  constructor
  · intro i
    by_cases h : i=A.root+1
    · subst i; right;simpa [ROM.push] using hl
    simpa only [ROM.push,update_of_ne h] using ha.safe i
  · intro i h
    change A.root+1 < i at h
    simpa only [ROM.push,update_of_ne h.ne'] using ha.tail i (by omega)
  · intro i
    by_cases h : i=A.root+1
    · subst i; simpa [ROM.push] using hs
    simpa only [ROM.push,update_of_ne h] using ha.small i

lemma Loaded.valid (h : A.Loaded) (E : Env Q R) (hl : limit Q R ≤ E.N)
    (hs : A.root < E.N) (hr : ∀ r, E.regs.val r + 1 < E.N) : Valid E A := by
  refine ⟨hl,hr,hs,fun x hx => h.tail x (by omega),?_,h.safe⟩
  intro x f
  have hh : (A.line x).yes < E.N ∧ (A.line x).no < E.N := by
    by_cases e : A.root < x
    · rw [h.tail x e]
      change 0 < E.N ∧ 0 < E.N
      omega
    rcases h.safe x with hd|⟨hy,hn⟩
    · rw [hd];change 0 < E.N ∧ 0 < E.N;omega
    exact ⟨hy.trans_le (by omega),hn.trans_le (by omega)⟩
  cases f with
  | tag => exact (Meta.small _).trans_le hl
  | key => exact (h.small _).trans_le hl
  | yes => exact hh.1
  | no => exact hh.2

omit [Fintype Q] [Fintype R] in
section
lemma Ext.refl (A : ROM Q R) : A.Ext A := ⟨le_rfl,fun _ _ => rfl⟩

lemma Ext.trans (h : A.Ext B) (g : B.Ext C) : A.Ext C :=
  ⟨h.le.trans g.le,fun i hi => (g.agree i (hi.trans h.le)).trans (h.agree i hi)⟩

lemma ext_push (A : ROM Q R) (l : Line Q R) : A.Ext (A.push l) :=
  ⟨Nat.le_succ _,fun i hi => by simp [push,show i ≠ A.root+1 by omega]⟩

lemma Ext.end_line (h : (A.push l).Ext B) : B.line (A.root+1) = l := by
  rw [h.agree _ (le_refl (A.root+1))]
  simp [push]

end
end ROM

variable [DecidableEq Q]

abbrev Profile (Q R : Type) [Fintype Q] [Fintype R] := Query Q R → Bool

def observe (E : Env Q R) (B : ROM Q R) (t : Tape) : Profile Q R :=
  fun q => q.op.run E B q.key.val (t.read q.first) (t.read q.second)

abbrev Action (Q R : Type) := Env Q R → ROM Q R → Tape → Option Tape

/-- A block can be assembled onto every loaded image, without changing old
addresses. Its semantics is valid under an arbitrary subsequent extension. -/
def Compiles (f : Action Q R) :=
  ∀ A : ROM Q R, A.Loaded → ∃ B, B.Loaded ∧ A.Ext B ∧
    ∀ D, B.Ext D → ∀ E a t, Exec E D ⟨B.root,a⟩ t (f E D t)

omit [DecidableEq Q] in
lemma zero_key : 0 < limit Q R := lt_of_lt_of_le (by decide : 0 < 129) (limit_large _ _)

lemma Compiles.reject : Compiles (Q := Q) (R := R) (fun _ _ _ => none) := by
  intro A h
  refine ⟨A.push dead,h.push ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩ zero_key,A.ext_push _,
    fun D hd E a t => .reject ?_⟩
  simp [ROM.fire,ROM.push,hd.end_line,dead,Line.fire]

lemma Compiles.keep : Compiles (Q := Q) (R := R) (fun _ _ t => some t) := by
  intro A h
  refine ⟨A.push {head := .finish},h.push ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩ zero_key,
    A.ext_push _,fun D hd E a t => .split ?_⟩
  simp [ROM.fire,ROM.push,hd.end_line,Line.fire]

variable {f g : Action Q R}

lemma Compiles.save (hf : Compiles f) (p : Pos) :
    Compiles (fun E B t => f E B (t.write p (t p).p)) := by
  intro A h
  obtain ⟨B,hb,he,hs⟩ := hf A h
  let l : Line Q R := {head := .save p, no := B.root}
  refine ⟨B.push l,hb.push ⟨Nat.zero_lt_succ _,Nat.lt_succ_self _⟩ zero_key,
    he.trans (B.ext_push _),?_⟩
  intro D hd E a t
  have ht : D.target ⟨(B.push l).root,a⟩ = p := by
    simp only [ROM.target,ROM.push,hd.end_line];rfl
  refine Exec.step (c' := ⟨B.root,0⟩) (d := (t p).p) ?_ ?_
  · rw [ht];unfold ROM.fire;dsimp only [ROM.push];rw [hd.end_line];rfl
  rw [ht]
  exact hs D ((B.ext_push _).trans hd) E _ _

lemma Compiles.branch (q : Query Q R) (hf : Compiles f) (hg : Compiles g) :
    Compiles (fun E D t => if observe E D t q then f E D t else g E D t) := by
  intro A h
  obtain ⟨B,hb,eab,sb⟩ := hf A h
  obtain ⟨C,hc,ebc,sc⟩ := hg B hb
  let l : Line Q R := ⟨.ask q.second q.op,q.key.val,B.root,C.root⟩
  let r : Line Q R := {head := .read q.first, no := C.root+1}
  have hl : (C.push l).Loaded := hc.push
    ⟨Nat.lt_succ_of_le ebc.le,Nat.lt_succ_self _⟩ q.key.isLt
  refine ⟨(C.push l).push r,hl.push ⟨Nat.zero_lt_succ _,Nat.lt_succ_self _⟩ zero_key,
    ((eab.trans ebc).trans (C.ext_push l)).trans (ROM.ext_push _ _),?_⟩
  intro D hd E a t
  have hi := (ROM.ext_push _ _).trans hd
  have hj := (C.ext_push _).trans hi
  have s : D.line ((C.push l).push r).root = r := hd.end_line
  have t' : D.line (C.root+1) = l := hi.end_line
  dsimp only
  let x := t.read q.first
  refine Exec.step (c' := ⟨C.root+1,x⟩) (d := (t (D.target ⟨((C.push l).push r).root,a⟩)).d) ?_ ?_
  · unfold ROM.fire ROM.target
    dsimp only;rw [s];rfl
  rw [Tape.write_self]
  refine Exec.step (c' := ⟨if observe E D t q then B.root else C.root,0⟩)
    (d := (t (D.target ⟨C.root+1,x⟩)).d) ?_ ?_
  · unfold ROM.fire ROM.target
    dsimp only;rw [t'];rfl
  rw [Tape.write_self]
  split
  · exact sb D (ebc.trans hj) E 0 t
  exact sc D hj E 0 t

lemma Compiles.stores (l : List Pos) :
    Compiles (Q := Q) (R := R) (fun _ _ t => some (saveList l t)) := by
  induction l with
  | nil => exact keep
  | cons p l ih => exact ih.save p

lemma Compiles.fixed (v : Verdict) :
    Compiles (Q := Q) (R := R) (fun _ _ t => v.out t) := by
  cases v with
  | reject => exact reject
  | keep => exact keep
  | commit => exact stores (Q := Q) (R := R) payload

variable [DecidableEq R]

def fill (qs : List (Query Q R)) (raw seed : Profile Q R) : Profile Q R :=
  fun q => if q ∈ qs then raw q else seed q

lemma fill_cons (q : Query Q R) (qs : List (Query Q R)) (raw seed : Profile Q R) :
    fill (q::qs) raw seed = fill qs raw (update seed q (raw q)) := by
  funext i
  by_cases hi : i=q
  · subst i;simp [fill]
  simp [fill,hi]

def job (F : Profile Q R → Verdict) : Action Q R :=
  fun E B t => (F (observe E B t)).out t

lemma Compiles.enumerate (F : Profile Q R → Verdict) (qs : List (Query Q R)) (s : Profile Q R) :
    Compiles (job fun raw => F (fill qs raw s)) := by
  induction qs generalizing s with
  | nil =>
    have h (raw : Profile Q R) : fill [] raw s = s := by funext i;simp [fill]
    simp only [h]
    exact fixed _
  | cons q l ih =>
    have e := branch q (ih (update s q true)) (ih (update s q false))
    convert e using 1
    funext E D t
    simp only [job, fill_cons]
    cases observe E D t q <;> rfl

/-- The finite profile includes *all* primitive observations. Consequently
any truth table on profiles has a single level-independent implementation. -/
theorem assemble (F : Profile Q R → Verdict) :
    ∃ B : ROM Q R, B.Loaded ∧ ∀ E t, Exec E B B.start t (job F E B t) := by
  let qs : List (Query Q R) := Finset.univ.toList
  let s : Profile Q R := fun _ => false
  have h (raw : Profile Q R) : fill qs raw s = raw := by
    funext i
    simp [fill,qs]
  have a := Compiles.enumerate F qs s
  simp only [h] at a
  obtain ⟨B,hB,_,he⟩ := a _ ROM.blank_loaded
  exact ⟨B,hB,fun E t => he _ (ROM.Ext.refl _) E _ t⟩

end
end PU2.Sim
