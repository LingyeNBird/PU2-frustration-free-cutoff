module

public import PU2.OneDUndecidableCodec

@[expose] public section


/-!
# Transport of a complete quadratic constraint

Each end of the input bond supplies a header and, for a pin test, a
source register. After validation these are enough to transport all
generators and all bans to another realization of the same observations.
The output endpoint need not pass any non-trap test.
-/
namespace PU2.Sim
open Register
noncomputable section

def hdr (s : Bool) := cert (if s then 11 else 10)
def src (s : Bool) := cert (if s then 14 else 13)

variable {Q R : Type} {M : CPU Q R}
variable {w v : Window Q R} {x x' y y' u u' z z' : Letter} {s : Bool}

def Needs (M : CPU Q R) (w : Window Q R) (s : Bool) : Meta Q R → Prop
  | .ask _ op => Extra M w (src s) op
  | _ => True

lemma Related.reshape (p : Related w v x x') : x' = ⟨x.j,x.role,x'.z,x'.c⟩ := by
  rw [p.addr,p.role]

variable [Fintype Q] [Fintype R]

structure Checked (M : CPU Q R) (w : Window Q R) (s : Bool) (x : Letter) : Prop where
  tag : (w.rom.line x.c.pc).head.code = w.atSlot (hdr s)
  info : Needs M w s (w.rom.line x.c.pc).head

variable [DecidableEq Q]

namespace Agree

variable (h : Agree w v)
include h

lemma ctrl_rest (p : Related w v x x') : x.c = rest ↔ x'.c = rest := by
  have hr (c : Control) : c = rest ↔ c.pc = 0 ∧ c.acc = 0 := by
    cases c; simp [rest]
  rw [hr,hr,h.zero p.pc,h.zero p.acc]

lemma ctrl_start (p : Related w v x x') : x.c = w.rom.start ↔ x'.c = v.rom.start := by
  have hr (c : Control) (B : ROM Q R) : c = B.start ↔ c.pc = B.root ∧ c.acc = 0 := by
    cases c;simp [ROM.start]
  rw [hr,hr,h.root p.pc,h.zero p.acc]

lemma cell_eq (p : Related w v x x') (q : Related w v y y') :
    x.z = y.z ↔ x'.z = y'.z := by
  have hr (a b : Cell) : a = b ↔ a.d = b.d ∧ a.p = b.p := by
    cases a;cases b;simp
  rw [hr,hr,h.eq p.data q.data,h.eq p.prop q.prop]

lemma ctrl_eq (p : Related w v x x') (q : Related w v y y') :
    x.c = y.c ↔ x'.c = y'.c := by
  have hr (a b : Control) : a = b ↔ a.pc = b.pc ∧ a.acc = b.acc := by
    cases a;cases b;simp
  rw [hr,hr,h.eq p.pc q.pc,h.eq p.acc q.acc]

lemma same (p : Related w v x x') (q : Related w v x y') : x' = y' := by
  have ec := (h.ctrl_eq p q).mp rfl
  have ez := (h.cell_eq p q).mp rfl
  rw [p.reshape,q.reshape,ec,ez]

lemma header (p : Related w v x x') (c : Checked M w s x) :
    (w.rom.line x.c.pc).head = (v.rom.line x'.c.pc).head :=
  (h.head p.pc (w.seen v (hdr s)) c.tag).2

lemma needs {k : Meta Q R} (c : Needs M w s k) : Needs M v s k := by
  cases k with
  | ask _ op => exact h.extra (op := op) c
  | _ => trivial

lemma checked (p : Related w v x x') (c : Checked M w s x) : Checked M v s x' := by
  refine ⟨(h.head p.pc (w.seen v (hdr s)) c.tag).1,?_⟩
  rw [← h.header p c]
  exact h.needs c.info

lemma bound (p : Related w v x x') : x'.Bounded (v.N+1) :=
  ⟨⟨Nat.lt_succ_of_le (h.le p.data).2,Nat.lt_succ_of_le (h.le p.prop).2⟩,
    Nat.lt_succ_of_le (h.le p.pc).2,Nat.lt_succ_of_le (h.le p.acc).2⟩

lemma permit (g : Guarded M w) (p : Related w v x x') (q : Related w v y y')
    (a : Checked M w false x) (b : Checked M w true y) :
    Permit M (w.env.up M) w.rom x y ↔ Permit M (v.env.up M) v.rom x' y' := by
  have hx : x.Bounded (w.env.up M).N := h.symm.bound p.symm
  have hy : y.Bounded (w.env.up M).N := h.symm.bound q.symm
  have hx' : x'.Bounded (v.env.up M).N := h.bound p
  have hy' : y'.Bounded (v.env.up M).N := h.bound q
  simp only [Permit,hx,hy,hx',hy',h.next g,Shape,Sane,Sound,p.addr,p.role,q.addr,q.role,
    h.ctrl_rest p,h.ctrl_rest q,h.header p a,h.header q b]

lemma fire (g : Guarded M w) (p : Related w v x x') (r : Related w v u u')
    (a : Checked M w s x)
    (hf : w.rom.fire (w.env.up M) x.c x.z = .tick u.c u.z.d) :
    v.rom.fire (v.env.up M) x'.c x'.z = .tick u'.c u'.z.d := by
  have hh := h.header p a
  have hi := a.info
  have hg (k : Bool) : Link w v (x.z.get k) (x'.z.get k) := by
    cases k
    · exact p.data
    exact p.prop
  have no : (w.rom.line x.c.pc).no = u.c.pc ↔ (v.rom.line x'.c.pc).no = u'.c.pc :=
    h.field p.pc r.pc .no
  have yes : (w.rom.line x.c.pc).yes = u.c.pc ↔ (v.rom.line x'.c.pc).yes = u'.c.pc :=
    h.field p.pc r.pc .yes
  have eq (c t : Control) (d e : ℕ) :
      Signal.tick c d = .tick t e ↔ c.pc=t.pc ∧ t.acc=c.acc ∧ d=e := by
    cases c;cases t;simp [and_assoc,eq_comm]
  unfold ROM.fire Line.fire at hf ⊢
  rw [← hh]
  generalize (w.rom.line x.c.pc).head = m at hf hi ⊢
  cases m with
  | trap | finish => contradiction
  | read j =>
    simp only [eq,no,h.eq r.acc (hg j.2),h.eq p.data r.data] at hf ⊢
    exact hf
  | save i =>
    simp only [eq,no,h.zero r.acc,h.eq p.prop r.data] at hf ⊢
    exact hf
  | ask j op =>
    have e := h.ask g p.acc (hg j.2) p.pc op (i := src s) hi
    simp only [eq,e,h.zero r.acc,h.eq p.data r.data] at hf ⊢
    split at hf <;> rename_i he <;> simp only [he,ite_true,ite_false,Bool.false_eq_true,
      yes,no] at hf ⊢ <;> exact hf

lemma unary (g : Guarded M w) (p : Related w v x x') (r : Related w v u u')
    (a : Checked M w s x) (he : Unary (w.env.up M) w.rom x u) :
    Unary (v.env.up M) v.rom x' u' := by
  cases he with
  | edit j d k l =>
    have hc := (h.ctrl_rest p).mp rfl
    have ht := (h.ctrl_rest r).mp rfl
    have hd := (h.eq p.data r.data).mp rfl
    rw [p.reshape,r.reshape,hc,ht]
    have hu : u'.z = ⟨x'.z.d,u'.z.p⟩ := by rw [hd]
    rw [hu]
    exact .edit j x'.z.d x'.z.p u'.z.p
  | tick b j t c c' d ht hf =>
    have hp := (h.eq p.prop r.prop).mp rfl
    have tgt : v.rom.target x'.c = (b,j) := by
      unfold ROM.target;rw [← h.header p a];exact ht
    have he' := h.fire g p r a hf
    rw [p.reshape,r.reshape]
    convert Unary.tick (E := v.env.up M) (B := v.rom) b j x'.z x'.c u'.c u'.z.d tgt he' using 1
    simp [hp]

lemma rule (g : Guarded M w) (p : Related w v x x') (q : Related w v y y')
    (r : Related w v u u') (t : Related w v z z')
    (a : Checked M w false x) (b : Checked M w true y)
    (he : Rule (w.env.up M) w.rom x y u z) :
    Rule (v.env.up M) v.rom x' y' u' z' := by
  cases he with
  | first hi he =>
    rw [← h.same q t]
    exact .first (p.addr ▸ q.addr ▸ hi) (h.unary g p r a he)
  | second hi he =>
    rw [← h.same p r]
    exact .second (p.addr ▸ q.addr ▸ hi) (h.unary g q t b he)
  | move m i j hi c hc d e =>
    have use : m.Uses x'.c := fun he => (h.ctrl_rest p).mp (hc he)
    have cr := (h.ctrl_rest r).mp rfl
    have cq := (h.ctrl_rest q).mp rfl
    have ct := (h.ctrl_eq p t).mp rfl
    have dr := (h.cell_eq p r).mp rfl
    have dt := (h.cell_eq q t).mp rfl
    rw [p.reshape,q.reshape,r.reshape,t.reshape,cr,cq,← ct,← dr,← dt]
    exact .move m i j hi _ use _ _
  | cross c d e =>
    have cr := (h.ctrl_rest r).mp rfl
    have cq := (h.ctrl_rest q).mp rfl
    have ct := (h.ctrl_eq p t).mp rfl
    have dr := (h.cell_eq p r).mp rfl
    have dt := (h.cell_eq q t).mp rfl
    rw [p.reshape,q.reshape,r.reshape,t.reshape,cr,cq,← ct,← dr,← dt]
    exact .cross _ _ _
  | launch d e =>
    have cp := (h.ctrl_rest p).mp rfl
    have cq := (h.ctrl_rest q).mp rfl
    have cr := (h.ctrl_start r).mp rfl
    have ct := (h.ctrl_rest t).mp rfl
    have dr := (h.cell_eq p r).mp rfl
    have dt := (h.cell_eq q t).mp rfl
    rw [p.reshape,q.reshape,r.reshape,t.reshape,cp,cq,cr,ct,← dr,← dt]
    exact .launch _ _
  | split c d e he =>
    have cq := (h.ctrl_rest q).mp rfl
    have cr := (h.ctrl_rest r).mp rfl
    have ct := (h.ctrl_rest t).mp rfl
    have dr := (h.cell_eq p r).mp rfl
    have dt := (h.cell_eq q t).mp rfl
    have hh := (h.header p a).symm.trans he
    rw [p.reshape,q.reshape,r.reshape,t.reshape,cq,cr,ct,← dr,← dt]
    exact .split _ _ _ hh

lemma edge (g : Guarded M w) (p : Related w v x x') (q : Related w v y y')
    (r : Related w v u u') (t : Related w v z z')
    (a : Checked M w false x) (b : Checked M w true y)
    (he : Edge (w.env.up M) w.rom x y u z) :
    Edge (v.env.up M) v.rom x' y' u' z' :=
  ⟨h.bound p,h.bound q,h.bound r,h.bound t,h.rule g p q r t a b he.step⟩

end Agree
end
end PU2.Sim
