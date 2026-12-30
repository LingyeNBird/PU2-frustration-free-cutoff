module

public import PU2.OneDUndecidableCore
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

@[expose] public section


/-!
# Finite control and an explicit finite set of registers

A dispatch tests at most one register for zero. Its register assignments
do not depend on the result of this test. This is the form needed by the
local instruction verifier.
-/
namespace PU2.Register

open Function

inductive Update (R : Type) where
  | zero
  | copy (j : R)
  | inc (j : R)
  | dec (j : R)
  deriving DecidableEq, Fintype

structure CPU (Q R : Type) where
  entry : Q
  input : R
  halt : Q → Bool
  probe : Q → R
  jump : Q → Bool → Q
  write : Q → R → Update R
  absorbing : ∀ q, halt q = true → ∀ b, jump q b = q

structure Registers (Q R : Type) where
  q : Q
  val : R → ℕ

variable {Q R : Type}

def Update.eval (v : R → ℕ) : Update R → ℕ
  | .zero => 0
  | .copy j => v j
  | .inc j => v j + 1
  | .dec j => v j - 1

namespace CPU

variable (M : CPU Q R)

def next (s : Registers Q R) : Registers Q R where
  q := M.jump s.q (decide (s.val (M.probe s.q) = 0))
  val r := (M.write s.q r).eval s.val

def init [DecidableEq R] (e : ℕ) : Registers Q R :=
  ⟨M.entry,fun j => if j=M.input then e else 0⟩

def run [DecidableEq R] (e t : ℕ) := M.next^[t] (M.init e)

lemma run_succ [DecidableEq R] (e t : ℕ) : M.run e (t+1) = M.next (M.run e t) :=
  iterate_succ_apply' _ _ _

lemma run_bound [DecidableEq R] (e t : ℕ) (r : R) : (M.run e t).val r ≤ e+t := by
  induction t generalizing r with
  | zero =>
    change (if r=M.input then e else 0) ≤ e+0
    split <;> omega
  | succ t ih =>
    rw [run_succ]
    change Update.eval (M.run e t).val _ ≤ _
    cases M.write (M.run e t).q r with
    | zero => exact Nat.zero_le _
    | copy j => exact (ih j).trans (by omega)
    | inc j => exact Nat.succ_le_succ (ih j)
    | dec j => exact (Nat.sub_le _ _).trans ((ih j).trans (by omega))

def stopped [DecidableEq R] (e t : ℕ) := M.halt (M.run e t).q = true

lemma stays [DecidableEq R] {e t u : ℕ} (h : M.stopped e t) (hle : t ≤ u) : M.stopped e u := by
  induction u, hle using Nat.le_induction with
  | base => exact h
  | succ u _ ih =>
    rw [stopped,run_succ]
    change M.halt (M.jump (M.run e u).q _) = true
    rw [M.absorbing _ ih]
    exact ih

end CPU

/-! ## The finite continuation graph of a statement -/

def jump : PC → Bool → PC
  | [],_ => []
  | .skip::l,_ => l
  | .set _ _::l,_ => l
  | .seq p q::l,_ => p::q::l
  | .loop i p::l,z => if z then l else p :: .loop i p :: l

def probe : PC → ℕ
  | .loop i _::_ => i
  | _ => 0

def fields : PC → ℕ → Update ℕ
  | .set i src::_,r =>
    if r=i then
      match src with
      | .zero => .zero
      | .copy j => .copy j
      | .inc j => .inc j
      | .dec j => .dec j
    else .copy r
  | _,r => .copy r

lemma dispatch (l : PC) (s : Store) :
    tick (l,s) = (jump l (decide (s (probe l) = 0)),fun r => (fields l r).eval s) := by
  cases l with
  | nil => rfl
  | cons p l =>
    cases p with
    | skip => rfl
    | seq => rfl
    | loop i p =>
      by_cases he : s i = 0 <;> simp [tick,jump,probe,he] <;> rfl
    | set i a =>
      apply Prod.ext
      · rfl
      funext j
      cases a <;> by_cases he : j = i <;> simp [tick,put,fields,he,Update.eval,Source.read]

def graph : Stmt → PC → Finset PC
  | .skip,l => {[Stmt.skip] ++ l}
  | .set i a,l => {.set i a::l}
  | .seq p q,l => insert (.seq p q::l) (graph p (q::l) ∪ graph q l)
  | .loop i p,l => insert (.loop i p::l) (graph p (.loop i p::l))

lemma graph_self (p : Stmt) (l : PC) : p::l ∈ graph p l := by
  cases p <;> simp [graph]

lemma graph_jump (p : Stmt) (l q : PC) (hq : q ∈ graph p l) (a : Bool) :
    jump q a = l ∨ jump q a ∈ graph p l := by
  induction p generalizing q l with
  | skip => simp [graph] at hq;subst q;exact .inl rfl
  | set => simp [graph] at hq;subst q;exact .inl rfl
  | seq f g ih ig =>
    rw [graph,Finset.mem_insert,Finset.mem_union] at hq
    rw [graph,Finset.mem_insert,Finset.mem_union]
    rcases hq with rfl|hq|hq
    · exact .inr (.inr (.inl (graph_self f _)))
    · rcases ih _ _ hq with h|h
      · exact .inr (.inr (.inr (h.symm ▸ graph_self g l)))
      · exact .inr (.inr (.inl h))
    · exact (ig _ _ hq).imp_right (fun h => .inr (.inr h))
  | loop i f ih =>
    rw [graph,Finset.mem_insert] at hq
    rw [graph,Finset.mem_insert]
    rcases hq with rfl|hq
    · cases a
      · exact .inr (.inr (graph_self f _))
      · exact .inl rfl
    · exact .inr (ih _ _ hq)

def labels (p : Stmt) := insert ([] : PC) (graph (boot p) [])

lemma labels_next (p : Stmt) (q : PC) (h : q ∈ labels p) (a : Bool) :
    jump q a ∈ labels p := by
  rw [labels,Finset.mem_insert] at *
  rcases h with rfl|h
  · exact .inl rfl
  exact graph_jump _ _ _ h a

def src : PC → ℕ
  | .set _ (.copy j)::_ | .set _ (.inc j)::_ | .set _ (.dec j)::_ => j
  | _ => 0

def bank (p : Stmt) : Finset ℕ :=
  insert 0 (((labels p).image probe) ∪ ((labels p).image src))

abbrev Label (p : Stmt) := ↥(labels p)
abbrev Reg (p : Stmt) := ↥(bank p)

def lower (p : Stmt) (j : ℕ) : Reg p :=
  if hj : j ∈ bank p then ⟨j,hj⟩ else ⟨0,by simp [bank]⟩

lemma lower_val (p : Stmt) (j : ℕ) (hj : j ∈ bank p) : (lower p j).val = j := by
  rw [lower,dite_eq_left hj]

def readBank (p : Stmt) (s : Store) : Reg p → ℕ := fun i => s i.val

def translate (p : Stmt) : Update ℕ → Update (Reg p)
  | .zero => .zero
  | .copy j => .copy (lower p j)
  | .inc j => .inc (lower p j)
  | .dec j => .dec (lower p j)

lemma translate_ok (p : Stmt) (s : Store) (q : Label p) (j : Reg p) :
    (translate p (fields q.val j.val)).eval (readBank p s) = (fields q.val j.val).eval s := by
  have hsrc : src q.val ∈ bank p :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ q.2))
  have hself := lower_val p j.val j.2
  have hs := lower_val p _ hsrc
  generalize q.val = l at hs ⊢
  cases l with
  | nil => simp [fields,translate,Update.eval,readBank,hself]
  | cons a l =>
    cases a with
    | skip | seq | loop => simp [fields,translate,Update.eval,readBank,hself]
    | set i a =>
      cases a <;> simp only [src] at hs <;> by_cases h : j.val = i <;>
        simp [fields,h,translate,Update.eval,readBank,hs,hself]

def cpu (p : Stmt) : CPU (Label p) (Reg p) where
  entry := ⟨[boot p],Finset.mem_insert_of_mem (graph_self (boot p) [])⟩
  input := ⟨0,by simp [bank]⟩
  halt q := q.val.isEmpty
  probe q := lower p (probe q.val)
  jump q z := ⟨jump q.val z,labels_next _ _ q.2 z⟩
  write q j := translate p (fields q.val j.val)
  absorbing := by
    intro q he b
    apply Subtype.ext
    have hq : q.val = [] := List.isEmpty_iff.mp he
    change jump q.val b = q.val
    rw [hq]
    rfl

lemma cpu_run (p : Stmt) (e k : ℕ) :
    let x := tick^[k] ([boot p],start e)
    ((cpu p).run e k).q.val = x.1 ∧ ((cpu p).run e k).val = readBank p x.2 := by
  induction k with
  | zero =>
    refine ⟨rfl,?_⟩
    funext j
    simp [CPU.run,CPU.init,readBank,cpu,start,Subtype.ext_iff]
  | succ k ih =>
    rw [CPU.run_succ,iterate_succ_apply']
    generalize tick^[k] ([boot p],start e) = x at *
    obtain ⟨l,s⟩ := x
    generalize (cpu p).run e k = y at *
    obtain ⟨q,u⟩ := y
    change q.val = l ∧ u = readBank p s at ih
    obtain ⟨rfl,rfl⟩ := ih
    dsimp only
    rw [dispatch]
    have hq : probe q.val ∈ bank p :=
      Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ q.2))
    refine ⟨?_,funext (translate_ok p s q)⟩
    change jump q.val (decide (s (lower p (probe q.val)).val = 0)) = jump q.val _
    rw [lower_val p _ hq]

theorem cpu_stopped_iff (p : Stmt) (e k : ℕ) :
    (cpu p).stopped e k ↔ Stops p e k := by
  change ((cpu p).run e k).q.val.isEmpty = true ↔ _
  rw [List.isEmpty_iff,(cpu_run p e k).1]
  rfl

end PU2.Register
