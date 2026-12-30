module

public import PU2.OneDUndecidableEffectiveFields

@[expose] public section


/-!
# Effective dispatch for arbitrary inputs

At level zero, a control test is constant and a pin test compares its
argument with either zero or the input. Table lookups have a finite tail
threshold, including lookups performed by instructions of the ROM itself.
-/
namespace PU2.Sim.Eff
open Register
noncomputable section
open scoped Classical

variable {Q R : Type} [Fintype Q] [Fintype R] [DecidableEq Q] [DecidableEq R]
  {α : Type} [Primcodable α] {e a b : α → ℕ} (A : Family Q R)

lemma test (he : Primrec e) (ha : Primrec a) (hb : Primrec b)
    (key : ℕ) (op : Test Q R) :
    Primrec fun i => op.run (A.start (e i)) A.rom key (a i) (b i) := by
  cases op with
  | eq => exact Primrec.eq.decide.comp ha hb
  | inc => exact Primrec.eq.decide.comp (Primrec.nat_add.comp ha (.const 1)) hb
  | last =>
    exact Primrec.eq.decide.comp (Primrec.nat_add.comp ha (.const 1)) (A.radix_prim.comp he)
  | literal => exact Primrec.eq.decide.comp ha (.const key)
  | root => exact Primrec.eq.decide.comp ha (.const A.rom.root)
  | ctrl q => exact Primrec.const (decide (A.cpu.entry=q))
  | pin r =>
    have h : Primrec fun i => (A.start (e i)).regs.val r := by
      simp only [Family.start,CPU.init]
      split
      · exact he
      exact .const _
    exact Primrec.eq.decide.comp ha h
  | field f =>
    have hp : PrimrecPred (fun i => (A.rom.line (a i)).field f=b i) :=
      lookup A.correct.loaded ha (fun i l => l.field f=b i)
        (fun l => Primrec.eq.comp (.const _) hb)
    exact hp.decide

variable {x u : α → Letter}

lemma tick_iff (p a d : ℕ) (y : Letter) :
    Signal.tick ⟨p,a⟩ d = .tick y.c y.z.d ↔ p=y.c.pc ∧ a=y.c.acc ∧ d=y.z.d := by
  rcases y with ⟨i,s,z,⟨c,b⟩⟩
  simp [and_assoc]

namespace Fields

variable (h : Fields x) (k : Fields u)

include k in
lemma tick {p a d : α → ℕ} (hp : Primrec p) (ha : Primrec a) (hd : Primrec d) :
    PrimrecPred (fun i => Signal.tick ⟨p i,a i⟩ (d i) = .tick (u i).c (u i).z.d) :=
  ((Primrec.eq.comp hp k.pc).and
    ((Primrec.eq.comp ha k.acc).and (Primrec.eq.comp hd k.d))).of_eq fun _ => (tick_iff ..).symm

include h k in
lemma line (he : Primrec e) (l : Line Q R) :
    PrimrecPred fun i =>
      l.fire (A.start (e i)) A.rom (x i).c.acc (x i).z = .tick (u i).c (u i).z.d := by
  unfold Line.fire
  cases l.head with
  | trap | finish => simp only [reduceCtorEq];exact trivialPred _
  | read s => exact k.tick (.const _) (h.data s.2) h.d
  | save => exact k.tick (.const _) (.const _) h.p
  | ask s op =>
    have ho := test A he h.acc (h.data s.2) l.key op
    exact k.tick (Primrec.ite (Primrec.eq.comp ho (.const true)) (.const _) (.const _))
      (.const _) h.d

include h k in
lemma fire (he : Primrec e) :
    PrimrecPred fun i =>
      A.rom.fire (A.start (e i)) (x i).c (x i).z = .tick (u i).c (u i).z.d :=
  lookup A.correct.loaded h.pc
    (fun i l => l.fire (A.start (e i)) A.rom (x i).c.acc (x i).z = .tick (u i).c (u i).z.d)
    (h.line A k he)

omit [DecidableEq R] in
include h in
lemma target (s : Bool) :
    PrimrecPred fun i => A.rom.target (x i).c = (s,(x i).j) := by
  refine lookup A.correct.loaded h.pc (fun i l => l.head.target = (s,(x i).j)) ?_
  intro l
  exact Primrec.eq.comp (.const _) ((Primrec.const s).pair h.j)

end Fields

omit [DecidableEq R] in
lemma unary_iff (E : Env Q R) (B : ROM Q R) (x u : Letter) :
    Unary E B x u ↔ x.j=u.j ∧ x.role=u.role ∧
      ((x.role=.h ∧ x.c=rest ∧ u.c=rest ∧ x.z.d=u.z.d) ∨
        ((∃ s : Bool, x.role=working s ∧ B.target x.c=(s,x.j)) ∧
          B.fire E x.c x.z = .tick u.c u.z.d ∧ x.z.p=u.z.p)) := by
  constructor
  · intro h
    cases h with
    | edit => exact ⟨rfl,rfl,.inl ⟨rfl,rfl,rfl,rfl⟩⟩
    | tick s _ _ _ _ _ ht hf => exact ⟨rfl,rfl,.inr ⟨⟨s,rfl,ht⟩,hf,rfl⟩⟩
  rcases x with ⟨j,s₀,⟨d,p⟩,c⟩
  rcases u with ⟨k,m,⟨a,b⟩,q⟩
  simp only
  rintro ⟨rfl,rfl,⟨rfl,rfl,rfl,rfl⟩|⟨⟨s,rfl,ht⟩,hf,rfl⟩⟩
  · exact .edit _ _ _ _
  exact .tick s _ _ _ _ _ ht hf

lemma Fields.unary (h : Fields x) (k : Fields u) (he : Primrec e) :
    PrimrecPred fun i => Unary (A.start (e i)) A.rom (x i) (u i) := by
  simp only [unary_iff]
  have edit := (Primrec.eq.comp h.role (.const Role.h)).and
    ((h.constant rest).and ((k.constant rest).and (Primrec.eq.comp h.d k.d)))
  have pos : PrimrecPred fun i => ∃ s : Bool,
      (x i).role=working s ∧ A.rom.target (x i).c=(s,(x i).j) :=
    finiteEx fun s => (Primrec.eq.comp h.role (.const (working s))).and (h.target A s)
  exact (Primrec.eq.comp h.j k.j).and ((Primrec.eq.comp h.role k.role).and
    (edit.or (pos.and ((h.fire A k he).and (Primrec.eq.comp h.p k.p)))))

end
end PU2.Sim.Eff
