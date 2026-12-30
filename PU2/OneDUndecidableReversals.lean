module

public import PU2.OneDUndecidableInternal

@[expose] public section


/-!
# Inverse firing steps and the four possible changes across a seam

Determinism identifies the outcome of a forward step from an arbitrary
intermediate configuration. A backwards step simply prepends one firing
to the successful run. Both claims include the overwritten-data case.
-/
namespace PU2.Sim
open Function Register

variable {Q R : Type} {B : ROM Q R} {c c' : Control} {a b : Cell}
    {t t' : Tape} {p : Pos} {s : Bool} {x y u v : Letter}

def Gate (B : ROM Q R) (c : Control) :=
  c = B.start ∨ (B.line c.pc).head = .finish

inductive Seam (B : ROM Q R) : Letter → Letter → Letter → Letter → Prop where
  | merge (a b : Cell) (c : Control) (hc : Gate B c) :
      Seam B (plain 63 .h a) (plain 0 .h b) ⟨63,.a,a,c⟩ (plain 0 .q b)
  | divide (a b : Cell) (c : Control) (hc : Gate B c) :
      Seam B ⟨63,.a,a,c⟩ (plain 0 .q b) (plain 63 .h a) (plain 0 .h b)
  | advance (a b : Cell) (c : Control) :
      Seam B ⟨63,.a,a,c⟩ (plain 0 .q b) (plain 63 .p a) ⟨0,.r,b,c⟩
  | retreat (a b : Cell) (c : Control) :
      Seam B (plain 63 .p a) ⟨0,.r,b,c⟩ ⟨63,.a,a,c⟩ (plain 0 .q b)

lemma Seam.symm (h : Seam B x y u v) : Seam B u v x y := by
  cases h with
  | merge a b c hc => exact .divide _ _ _ hc
  | divide a b c hc => exact .merge _ _ _ hc
  | advance => exact .retreat _ _ _
  | retreat => exact .advance _ _ _

lemma Seam.ordinary (h : Seam B x y u v) (hx : x.role.right=.post) :
    x.role=.h ∧ y.role=.h ∧ Gate B u.c ∧ u=⟨63,.a,x.z,u.c⟩ ∧ v=plain 0 .q y.z := by
  cases h with
  | merge _ _ _ hc => exact ⟨rfl,rfl,hc,rfl,rfl⟩
  | _ => contradiction

lemma Seam.east (h : Seam B x y u v) (hx : x.role.right=.east) :
    x.role=.a ∧
    ((Gate B x.c ∧ u=plain 63 .h x.z ∧ v=plain 0 .h y.z) ∨
      (u=plain 63 .p x.z ∧ v=⟨0,.r,y.z,x.c⟩)) := by
  cases h with
  | divide _ _ _ hc => exact ⟨rfl,.inl ⟨hc,rfl,rfl⟩⟩
  | advance => exact ⟨rfl,.inr ⟨rfl,rfl⟩⟩
  | _ => contradiction

lemma Seam.west (h : Seam B x y u v) (hx : x.role.right=.pre) :
    y.role=.r ∧ u=⟨63,.a,x.z,y.c⟩ ∧ v=plain 0 .q y.z := by
  cases h with
  | retreat => exact ⟨rfl,rfl,rfl⟩
  | _ => contradiction

lemma Seam.left_head (h : Seam B x y u v) :
    x.role=.h ∨ x.role=.a ∨ x.role=.p := by
  cases h <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)

lemma Seam.right_head (h : Seam B x y u v) :
    y.role=.h ∨ y.role=.q ∨ y.role=.r := by
  cases h <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)

lemma Tape.Bounded.update {N : ℕ} (h : t.Bounded N) (p : Pos) (hz : a.Bounded N) :
    Tape.Bounded N (Function.update t p a) := by
  intro j
  by_cases he : j=p
  · subst j;rw [update_self];exact hz
  rw [update_of_ne he]
  exact h _

lemma half_update (t : Tape) (s : Bool) (j : Site) (z : Cell) :
    half (update t (s,j) z) s = update (half t s) j z := by
  funext i
  by_cases h : i=j
  · subst i;simp [half]
  simp [half,h]

lemma half_unchanged (t : Tape) {b : Bool} (h : b ≠ s) (j : Site) (z : Cell) :
    half (update t (s,j) z) b = half t b := by
  funext i
  simp [half,h]

variable [Fintype Q] [Fintype R] [DecidableEq Q] {E : Env Q R}

lemma Rule.seam (h : Rule E B x y u v) (ha : x.j = 63) : Seam B x y u v := by
  have hn (i j : Site) (he : i=63) (a : Adj i j) : False := by
    subst i;unfold Adj at a;change 63+1=j.val at a;omega
  cases h with
  | first a | second a | move _ _ _ a => exact False.elim (hn _ _ ha a)
  | launch => exact .merge _ _ _ (.inl rfl)
  | split _ _ _ he => exact .divide _ _ _ (.inr he)
  | cross => exact .advance _ _ _

lemma Swap.seam (h : Swap E B x y u v) (ha : x.j = 63) : Seam B x y u v := by
  have hu := h.frame.1.symm.trans ha
  rcases h with h|h
  · exact h.step.seam ha
  exact (h.step.seam hu).symm

lemma Unary.fire (h : Unary E B x u) (hx : x.role = working s) :
    B.target x.c = (s,x.j) ∧ B.fire E x.c x.z = .tick u.c u.z.d ∧ u.z.p=x.z.p := by
  cases h with
  | edit => cases s <;> contradiction
  | tick b j z c c' d ht hf =>
    have e : b=s := by cases b <;> cases s <;> first | rfl | contradiction
    subst b
    exact ⟨ht,hf,rfl⟩

lemma Exec.after {d : ℕ} {out : Option Tape}
    (h : Exec E B c t out) (hf : B.fire E c (t (B.target c)) = .tick c' d) :
    Exec E B c' (t.write (B.target c) d) out := by
  cases h with
  | reject he | split he => rw [hf] at he;contradiction
  | step he h' => rw [hf] at he;cases he;exact h'

lemma Exec.good (h : Exec E B c t (some t')) : (B.line c.pc).head ≠ .trap := by
  intro he
  have e := (ROM.reject_iff (B := B) (E := E) c (t (B.target c))).mpr he
  have := h.unique (.reject e)
  contradiction

lemma Exec.finished (h : Exec E B c t (some t')) (he : (B.line c.pc).head=.finish) : t=t' :=
  Option.some.inj ((Exec.split ((ROM.split_iff _ _).mpr he)).unique h)

lemma Point.execute (p : Pos)
    (h : Point E B ⟨p.2,working p.1,t p,c⟩ ⟨p.2,working p.1,a,c'⟩)
    (e : Exec E B c t (some t')) : Exec E B c' (update t p a) (some t') := by
  rcases h with h|h
  · obtain ⟨ht,hf,hp⟩ := h.fire (s := p.1) rfl
    change B.target c = p at ht
    change B.fire E c (t p) = .tick c' a.d at hf
    change a.p = (t p).p at hp
    have he := e.after (d := a.d) (c' := c') (by rw [ht];exact hf)
    rw [ht,Tape.write,← hp] at he
    exact he
  obtain ⟨ht,hf,hp⟩ := h.fire (s := p.1) rfl
  change B.target c' = p at ht
  change B.fire E c' a = .tick c (t p).d at hf
  change (t p).p = a.p at hp
  refine Exec.step (c' := c) (d := (t p).d) ?_ ?_
  · rw [ht,update_self];exact hf
  rw [ht,Tape.write,update_self,← hp,update_idem]
  rw [show update t p ⟨(t p).d,(t p).p⟩ = t from update_eq_self _ _]
  exact e

end PU2.Sim
