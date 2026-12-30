module

public import PU2.OneDUndecidableAssembly

@[expose] public section


/-!
# What a bounded verifier can observe

The two windows can have different radices, CPU states and even different
ROMs. Equal Boolean profiles give exactly the comparisons used by the local
checker. A parent digit is either a child digit or the one extra top value.
-/
namespace PU2.Sim
open Register
noncomputable section

structure Window (Q R : Type) where
  env : Env Q R
  rom : ROM Q R
  t : Tape

variable {Q R : Type}
variable {w v : Window Q R} {x x' y y' : ℕ}

def Window.N (w : Window Q R) := w.env.N

def Window.atSlot (w : Window Q R) := w.t.read

/-- The same physical witness slot on the two tapes. -/
def Seen (w v : Window Q R) (x x' : ℕ) : Prop :=
  ∃ i, x = w.atSlot i ∧ x' = v.atSlot i

def Link (w v : Window Q R) (x x' : ℕ) : Prop :=
  Seen w v x x' ∨ (x=w.N ∧ x'=v.N)

lemma Seen.symm (h : Seen w v x x') : Seen v w x' x := by
  obtain ⟨i,rfl,rfl⟩ := h
  exact ⟨i,rfl,rfl⟩

lemma Link.symm (h : Link w v x x') : Link v w x' x :=
  h.imp Seen.symm And.symm

lemma Window.seen (w v : Window Q R) (i : Slot) : Seen w v (w.atSlot i) (v.atSlot i) :=
  ⟨i,rfl,rfl⟩

variable [Fintype Q] [Fintype R]

structure Legal (w : Window Q R) : Prop where
  ok : Valid w.env w.rom
  bound : w.t.Bounded w.N

lemma Legal.lt (h : Legal w) (i : Slot) : w.atSlot i < w.N := (h.bound i.1).get _

variable [DecidableEq Q]

structure Agree (w v : Window Q R) : Prop where
  left : Legal w
  right : Legal v
  obs : observe w.env w.rom w.t = observe v.env v.rom v.t

namespace Agree

variable (h : Agree w v)
include h

lemma symm : Agree v w := ⟨h.right,h.left,h.obs.symm⟩

lemma lt (s : Seen w v x x') : x < w.N ∧ x' < v.N := by
  obtain ⟨i,rfl,rfl⟩ := s
  exact ⟨h.left.lt i,h.right.lt i⟩

lemma le (s : Link w v x x') : x ≤ w.N ∧ x' ≤ v.N := by
  rcases s with s | ⟨rfl,rfl⟩
  · exact ⟨(h.lt s).1.le,(h.lt s).2.le⟩
  exact ⟨le_rfl,le_rfl⟩

lemma test (op : Test Q R) (key : ℕ) (hk : key < limit Q R) (s : Seen w v x x')
    (u : Seen w v y y') :
    op.run w.env w.rom key x y = op.run v.env v.rom key x' y' := by
  obtain ⟨i,rfl,rfl⟩ := s
  obtain ⟨j,rfl,rfl⟩ := u
  exact congrFun h.obs ⟨i,j,op,⟨key,hk⟩⟩

lemma binary (op : Test Q R) (s : Seen w v x x') (u : Seen w v y y') :
    op.run w.env w.rom 0 x y = op.run v.env v.rom 0 x' y' :=
  h.test op 0 zero_key s u

lemma ctrl : w.env.regs.q = v.env.regs.q := by
  have e := w.seen v (center,false)
  have he := h.binary (.ctrl v.env.regs.q) e e
  simpa [Test.run] using he

lemma pin (s : Seen w v x x') (r : R) :
    x = w.env.regs.val r ↔ x' = v.env.regs.val r := by
  simpa [Test.run] using h.binary (.pin r) s s

lemma literal (s : Link w v x x') {k : ℕ} (hk : k < limit Q R) :
    x=k ↔ x'=k := by
  rcases s with s|⟨rfl,rfl⟩
  · simpa [Test.run] using h.test .literal k hk s s
  have ha : k < w.N := hk.trans_le h.left.ok.large
  have hb : k < v.N := hk.trans_le h.right.ok.large
  omega

lemma small (s : Link w v x x') {k : ℕ} (hk : k ≤ 128) :
    x=k ↔ x'=k := h.literal s (lt_of_lt_of_le (by omega) (limit_large Q R))

lemma zero (s : Link w v x x') : x=0 ↔ x'=0 := h.literal s zero_key

lemma top (s : Link w v x x') : x=w.N ↔ x'=v.N := by
  rcases s with s|⟨rfl,rfl⟩
  · have := h.lt s;omega
  simp

lemma eq (s : Link w v x x') (u : Link w v y y') :
    x=y ↔ x'=y' := by
  rcases u with u|⟨rfl,rfl⟩
  · rcases s with s|⟨rfl,rfl⟩
    · simpa [Test.run] using h.binary .eq s u
    have := h.lt u;omega
  exact h.top s

lemma inc (s : Link w v x x') (u : Link w v y y') :
    x+1=y ↔ x'+1=y' := by
  rcases s with s|⟨rfl,rfl⟩
  · rcases u with u|⟨rfl,rfl⟩
    · simpa [Test.run] using h.binary .inc s u
    simpa [Test.run,Window.N] using h.binary .last s s
  have := h.le u;omega

lemma dec (s : Link w v x x') (u : Link w v y y') :
    x=y-1 ↔ x'=y'-1 := by
  have := h.zero u
  have := h.zero s
  have := h.inc s u
  omega

lemma root (s : Link w v x x') : x = w.rom.root ↔ x' = v.rom.root := by
  rcases s with s|⟨rfl,rfl⟩
  · simpa [Test.run] using h.binary .root s s
  exact iff_of_false h.left.ok.entry.ne' h.right.ok.entry.ne'

lemma field (s : Link w v x x') (u : Link w v y y') (f : Field) :
    (w.rom.line x).field f = y ↔ (v.rom.line x').field f = y' := by
  rcases u with u|⟨rfl,rfl⟩
  · rcases s with s|⟨rfl,rfl⟩
    · simpa [Test.run] using h.binary (.field f) s u
    rw [h.left.ok.tail w.N le_rfl,h.right.ok.tail v.N le_rfl]
    have hk : (dead : Line Q R).field f < limit Q R := by
      cases f
      · exact Meta.small _
      all_goals exact zero_key
    exact (eq_comm.trans (h.literal (.inl u) hk)).trans eq_comm
  exact iff_of_false (h.left.ok.low _ _).ne (h.right.ok.low _ _).ne

/-- A field witness for the header of a line identifies its complete
finite instruction header, including both target coordinates. -/
lemma head (s : Link w v x x') (u : Seen w v y y')
    (hw : (w.rom.line x).head.code = y) :
    (v.rom.line x').head.code = y' ∧ (w.rom.line x).head = (v.rom.line x').head := by
  have hh : (v.rom.line x').head.code = y' := (h.field s (.inl u) .tag).mp hw
  refine ⟨hh,Meta.code_injective ?_⟩
  exact ((h.literal (.inl u) (w.rom.line x).head.small).mp hw.symm).symm.trans hh.symm

end Agree

/-- Access to a digit on the proposal tape. -/
def cert (j : Site) : Slot := ((false,j),true)

def guard (w : Window Q R) := w.atSlot (cert 12)

def Guarded (M : CPU Q R) (w : Window Q R) :=
  guard w = w.env.regs.val (M.probe w.env.regs.q)

variable {M : CPU Q R}

lemma Agree.guard (h : Agree w v) (hw : Guarded M w) : Guarded M v := by
  unfold Guarded
  rw [← h.ctrl]
  exact (h.pin (w.seen v (cert 12)) _).mp hw

lemma Agree.next (h : Agree w v) (hw : Guarded M w) :
    (w.env.up M).regs.q = (v.env.up M).regs.q := by
  have hv := h.guard hw
  unfold Guarded at hw hv
  simp only [Env.up,CPU.next,← hw,← hv]
  have hh : Sim.guard w = 0 ↔ Sim.guard v = 0 := h.zero (.inl (w.seen _ (cert 12)))
  simp only [hh,h.ctrl]

def fromReg (M : CPU Q R) (q : Q) (j : R) : R :=
  match M.write q j with
  | .zero => j
  | .copy r | .inc r | .dec r => r

def SourceOK (M : CPU Q R) (w : Window Q R) (i : Slot) (j : R) :=
  w.atSlot i = w.env.regs.val (fromReg M w.env.regs.q j)

lemma Agree.source (h : Agree w v) {i : Slot} {j : R} (hs : SourceOK M w i j) :
    SourceOK M v i j := by
  unfold SourceOK
  rw [← h.ctrl]
  exact (h.pin (w.seen v i) _).mp hs

lemma Agree.next_pin (h : Agree w v) (s : Link w v x x') {i : Slot} {j : R}
    (hs : SourceOK M w i j) :
    x = (w.env.up M).regs.val j ↔ x' = (v.env.up M).regs.val j := by
  have hv := h.source hs
  unfold SourceOK fromReg at hs hv
  simp only [Env.up,CPU.next,← h.ctrl] at hv ⊢
  have e : Link w v (w.atSlot i) (v.atSlot i) := .inl (w.seen v i)
  generalize M.write w.env.regs.q j = z at hs hv ⊢
  cases z <;> simp only [Update.eval] at hs hv ⊢
  · exact h.zero s
  · rw [← hs,← hv];exact h.eq s e
  · rw [← hs,← hv];exact (eq_comm.trans (h.inc e s)).trans eq_comm
  · rw [← hs,← hv];exact h.dec s e

def Extra (M : CPU Q R) (w : Window Q R) (i : Slot) : Test Q R → Prop
  | .pin r => SourceOK M w i r
  | _ => True

lemma Agree.extra (h : Agree w v) {i : Slot} {op : Test Q R} (he : Extra M w i op) :
    Extra M v i op := by
  cases op <;> try trivial
  exact h.source he

/-- Each parent test is implemented by child tests. The possibly large
literal used in a parent comparison is inspected as a ROM field. -/
lemma Agree.ask (h : Agree w v) (hw : Guarded M w) (s : Link w v x x') (u : Link w v y y')
    {pc pc' : ℕ} (p : Link w v pc pc') (op : Test Q R) {i : Slot} (he : Extra M w i op) :
    op.run (w.env.up M) w.rom (w.rom.line pc).key x y =
      op.run (v.env.up M) v.rom (v.rom.line pc').key x' y' := by
  cases op with
  | eq => simp [Test.run,h.eq s u]
  | inc => simp [Test.run,h.inc s u]
  | last => simpa [Test.run,Env.up,Window.N] using h.top s
  | root => simp [Test.run,h.root s]
  | ctrl q => simp [Test.run,h.next hw]
  | pin r =>
    have ee : SourceOK M w i r := he
    simp [Test.run,h.next_pin s ee]
  | literal =>
    have e : x = (w.rom.line pc).key ↔ x' = (v.rom.line pc').key :=
      (eq_comm.trans (h.field p s .key)).trans eq_comm
    simp [Test.run,e]
  | field f => simp [Test.run,h.field s u f]

end
end PU2.Sim
