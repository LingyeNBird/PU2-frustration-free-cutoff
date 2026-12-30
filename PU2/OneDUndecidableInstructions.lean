module

public import PU2.OneDUndecidableFiniteControl
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sigma

@[expose] public section


/-!
# The local interpreter

An activation leases two consecutive blocks. Its control has two scalar
registers. There is no stack. An instruction first travels to a fixed cell
and then fires there. This file treats the firing steps. Every address has
a defined response, including addresses beyond the loaded program.
-/
namespace PU2.Sim

open Register Function
noncomputable section

abbrev Site := Fin 64
abbrev Pos := Bool × Site
abbrev Slot := Pos × Bool

def center : Pos := (false,63)

def rank (p : Pos) : ℕ := if p.1 then 64+p.2.val else p.2.val

lemma rank_injective : Injective rank := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  cases a <;> cases b <;> simp [rank,Fin.ext_iff] at * <;> omega

structure Cell where
  d : ℕ
  p : ℕ
  deriving DecidableEq

def Cell.get (s : Cell) (b : Bool) := if b then s.p else s.d

def Cell.Bounded (N : ℕ) (s : Cell) : Prop := s.d < N ∧ s.p < N

lemma Cell.Bounded.get {N : ℕ} {s : Cell} (h : s.Bounded N) (b : Bool) : s.get b < N :=
  by cases b;exact h.1;exact h.2

abbrev Tape := Pos → Cell

def Tape.read (t : Tape) (s : Slot) : ℕ := (t s.1).get s.2

def Tape.write (t : Tape) (i : Pos) (x : ℕ) : Tape := update t i ⟨x,(t i).p⟩

@[simp] lemma Tape.write_self (t : Tape) (i : Pos) : t.write i (t i).d = t := by
  unfold write
  exact update_eq_self i t

def Tape.Bounded (N : ℕ) (t : Tape) := ∀ i, (t i).Bounded N

lemma Tape.Bounded.write {N : ℕ} {t : Tape} (ht : t.Bounded N) (i : Pos) {x : ℕ}
    (hx : x < N) : (t.write i x).Bounded N := by
  intro j
  by_cases h : j=i
  · subst j
    rw [Tape.write,update_self]
    exact ⟨hx,(ht i).2⟩
  rw [Tape.write,update_of_ne h]
  exact ht j

structure Control where
  pc : ℕ
  acc : ℕ
  deriving DecidableEq

def Control.Bounded (N : ℕ) (c : Control) := c.pc < N ∧ c.acc < N

structure Env (Q R : Type) where
  N : ℕ
  regs : Registers Q R

variable {Q R : Type}

def Env.up (E : Env Q R) (M : CPU Q R) : Env Q R := ⟨E.N+1,M.next E.regs⟩

inductive Field where
  | tag | key | yes | no
  deriving Fintype, DecidableEq

/-- Binary tests with one accumulator and one cell operand. -/
inductive Test (Q R : Type) where
  | eq | inc | last | literal | root
  | ctrl (q : Q)
  | pin (r : R)
  | field (f : Field)
  deriving Fintype, DecidableEq

/-- The header alphabet is fixed *before* assigning instruction addresses. -/
inductive Meta (Q R : Type) where
  | trap | finish
  | read (s : Slot)
  | ask (s : Slot) (op : Test Q R)
  | save (i : Pos)
  deriving Fintype, DecidableEq

def Meta.target : Meta Q R → Pos
  | .trap | .finish => center
  | .read s | .ask s _ => s.1
  | .save i => i

structure Line (Q R : Type) where
  head : Meta Q R
  key : ℕ := 0
  yes : ℕ := 0
  no : ℕ := 0
  deriving DecidableEq

def dead : Line Q R := {head := .trap}

structure ROM (Q R : Type) where
  root : ℕ
  line : ℕ → Line Q R

def ROM.start (B : ROM Q R) : Control := ⟨B.root,0⟩

def Line.Back (pc : ℕ) (l : Line Q R) : Prop := l.yes < pc ∧ l.no < pc

def ROM.Safe (B : ROM Q R) : Prop :=
  ∀ pc, B.line pc = dead ∨ (B.line pc).Back pc

inductive Signal where
  | reject | split
  | tick (next : Control) (d : ℕ)
  deriving DecidableEq

variable [Fintype Q] [Fintype R]

def Meta.code (m : Meta Q R) := (Fintype.equivFin (Meta Q R) m).val

lemma Meta.code_injective : Injective (Meta.code (Q := Q) (R := R)) :=
  Fin.val_injective.comp (Fintype.equivFin _).injective

def limit (Q R : Type) [Fintype Q] [Fintype R] : ℕ := Fintype.card (Meta Q R) + 129

lemma limit_large (Q R : Type) [Fintype Q] [Fintype R] : 129 ≤ limit Q R :=
  Nat.le_add_left _ _

lemma Meta.small (m : Meta Q R) : m.code < limit Q R :=
  lt_of_lt_of_le (Fintype.equivFin _ m).isLt (Nat.le_add_right _ _)

def Line.field (l : Line Q R) : Field → ℕ
  | .tag => l.head.code
  | .key => l.key
  | .yes => l.yes
  | .no => l.no

/-- The uniform operating range at a level. Only the radix and CPU state
change with the level. All fields, including default fields, fit in one digit. -/
structure Valid (E : Env Q R) (B : ROM Q R) : Prop where
  large : limit Q R ≤ E.N
  regs : ∀ r, E.regs.val r + 1 < E.N
  entry : B.root < E.N
  tail : ∀ x, E.N ≤ x → B.line x = dead
  low : ∀ x f, (B.line x).field f < E.N
  safe : B.Safe

variable {E : Env Q R} {B : ROM Q R}

lemma Valid.size (h : Valid E B) : 129 ≤ E.N := (limit_large Q R).trans h.large

lemma Valid.start (h : Valid E B) : B.start.Bounded E.N :=
  ⟨h.entry,lt_of_lt_of_le (by decide : 0 < 129) h.size⟩

lemma Valid.up (h : Valid E B) (M : CPU Q R) : Valid (E.up M) B := by
  refine ⟨h.large.trans (Nat.le_succ _),?_,Nat.lt_succ_of_lt h.entry,
    fun x hx => h.tail x (le_trans (Nat.le_succ _) hx),
    fun x f => Nat.lt_succ_of_lt (h.low x f),h.safe⟩
  intro r
  change (M.write E.regs.q r).eval E.regs.val + 1 < E.N + 1
  have hs := h.size
  have hr := h.regs
  cases M.write E.regs.q r with
  | zero => simp [Update.eval];omega
  | copy j | inc j | dec j => have := hr j; simp only [Update.eval]; omega

variable [DecidableEq Q]

def Test.run (E : Env Q R) (B : ROM Q R) (key x y : ℕ) : Test Q R → Bool
  | .eq => decide (x=y)
  | .inc => decide (x+1=y)
  | .last => decide (x+1=E.N)
  | .literal => decide (x=key)
  | .root => decide (x=B.root)
  | .ctrl q => decide (E.regs.q=q)
  | .pin r => decide (x=E.regs.val r)
  | .field f => decide ((B.line x).field f=y)

def Line.fire (E : Env Q R) (B : ROM Q R) (a : ℕ) (z : Cell) (l : Line Q R) : Signal :=
  match l.head with
  | .trap => .reject
  | .finish => .split
  | .read s => .tick ⟨l.no,z.get s.2⟩ z.d
  | .ask s op => .tick ⟨if op.run E B l.key a (z.get s.2) then l.yes else l.no,0⟩ z.d
  | .save _ => .tick ⟨l.no,0⟩ z.p

def ROM.target (B : ROM Q R) (c : Control) := (B.line c.pc).head.target

def ROM.fire (E : Env Q R) (B : ROM Q R) (c : Control) (z : Cell) :=
  (B.line c.pc).fire E B c.acc z

lemma ROM.decreases (h : B.Safe) {c c' : Control} {z : Cell} {d : ℕ}
    (ht : B.fire E c z = .tick c' d) : c'.pc < c.pc := by
  unfold ROM.fire at ht
  rcases h c.pc with he|⟨hy,hn⟩
  · simp [he,dead,Line.fire] at ht
  unfold Line.fire at ht
  split at ht <;> cases ht <;> simp only
  · exact hn
  · split <;> assumption
  · exact hn

lemma Valid.tick (h : Valid E B) {c c' : Control} {z : Cell} {d : ℕ}
    (hz : z.Bounded E.N) (ht : B.fire E c z = .tick c' d) :
    c'.Bounded E.N ∧ d < E.N := by
  have hy : (B.line c.pc).yes < E.N := h.low c.pc .yes
  have hn : (B.line c.pc).no < E.N := h.low c.pc .no
  have hp := h.size
  unfold ROM.fire Line.fire at ht
  split at ht <;> cases ht
  · exact ⟨⟨hn,hz.get _⟩,hz.1⟩
  · refine ⟨⟨?_,by change 0 < E.N;omega⟩,hz.1⟩
    dsimp
    split <;> assumption
  · exact ⟨⟨hn,by change 0 < E.N;omega⟩,hz.2⟩

/-- Total big-step semantics. Rejecting runs are kept explicit. -/
inductive Exec (E : Env Q R) (B : ROM Q R) : Control → Tape → Option Tape → Prop where
  | reject {c t} (h : B.fire E c (t (B.target c)) = .reject) : Exec E B c t none
  | split {c t} (h : B.fire E c (t (B.target c)) = .split) : Exec E B c t (some t)
  | step {c t c' d out} (h : B.fire E c (t (B.target c)) = .tick c' d)
      (rest : Exec E B c' (t.write (B.target c) d) out) : Exec E B c t out

lemma Exec.unique {c t a b} (ha : Exec E B c t a) (hb : Exec E B c t b) : a=b := by
  induction ha generalizing b with
  | reject h | split h => cases hb <;> first | rfl | grind
  | step h _ ih =>
    cases hb with
    | reject h' | split h' => rw [h] at h'; contradiction
    | step h' hb =>
      rw [h] at h'
      cases h'
      exact ih hb

lemma ROM.terminates (h : B.Safe) (E : Env Q R) (c : Control) (t : Tape) :
    ∃ out, Exec E B c t out := by
  cases he : B.fire E c (t (B.target c)) with
  | reject => exact ⟨_,.reject he⟩
  | split => exact ⟨_,.split he⟩
  | tick c' d =>
    have hh := ROM.decreases h he
    obtain ⟨out,hr⟩ := ROM.terminates h E c' (t.write (B.target c) d)
    exact ⟨out,.step he hr⟩
termination_by c.pc

lemma Exec.preserves {c t out} (h : Valid E B) (hr : Exec E B c t out)
    (ht : t.Bounded E.N) : ∀ u, out = some u → u.Bounded E.N := by
  induction hr with
  | reject => simp
  | split => rintro u ⟨⟩;exact ht
  | step he _ ih => exact ih (ht.write _ (h.tick (ht _) he).2)

def ROM.result (E : Env Q R) (B : ROM Q R) (h : B.Safe) (c : Control) (t : Tape) :=
  (ROM.terminates h E c t).choose

lemma Exec.result {c t out} (hr : Exec E B c t out) (h : B.Safe) :
    B.result E h c t = out :=
  Exec.unique (ROM.terminates h E c t).choose_spec hr

end
end PU2.Sim
