module

public import PU2.OneDUndecidableTransport

@[expose] public section


/-!
# A single finite verifier for every level

This is the self-inspection step. We first factor the specification through
a fixed finite set of Boolean observations for arbitrary loaded images.
Only then do we assemble that finite truth table. Its program size and
contents are independent of the input and of the level.
-/
namespace PU2.Sim
open Register
noncomputable section
open scoped Classical

variable {Q R : Type}
variable [Fintype Q] [Fintype R] [DecidableEq Q]

def Input (w : Window Q R) (x y : Letter) := Reads w false false x ∧ Reads w true false y
def Output (w : Window Q R) (x y : Letter) := Reads w false true x ∧ Reads w true true y

structure Evidence (M : CPU Q R) (w : Window Q R) (x y : Letter) : Prop where
  guard : Guarded M w
  left : Checked M w false x
  right : Checked M w true y

/-- Failed auxiliary checks on an otherwise legitimate input are harmless. -/
def MayStay (M : CPU Q R) (w : Window Q R) :=
  ∃ x y, Input w x y ∧ (Evidence M w x y → Permit M (w.env.up M) w.rom x y)

/-- A commit needs a fully checked witness of a generator, not a claim
that the two endpoints lie outside the zero set. -/
def MayWrite (M : CPU Q R) (w : Window Q R) :=
  ∃ x y u z, Input w x y ∧ Output w u z ∧ Evidence M w x y ∧
    Edge (w.env.up M) w.rom x y u z

def verdict (M : CPU Q R) (w : Window Q R) : Verdict :=
  if MayWrite M w then .commit else if MayStay M w then .keep else .reject

variable {M : CPU Q R} {w v : Window Q R} {x y x' y' u z : Letter}

omit [Fintype Q] [Fintype R] [DecidableEq Q] in
lemma Input.unique (h : Input w x y) (p : Input w x' y') : x=x' ∧ y=y' :=
  ⟨h.1.unique p.1,h.2.unique p.2⟩

omit [Fintype Q] [Fintype R] [DecidableEq Q] in
lemma Output.unique (h : Output w x y) (p : Output w x' y') : x=x' ∧ y=y' :=
  ⟨h.1.unique p.1,h.2.unique p.2⟩

namespace Agree

variable (h : Agree w v)
include h

lemma evidence (p : Related w v x x') (q : Related w v y y') (a : Evidence M w x y) :
    Evidence M v x' y' :=
  ⟨h.guard a.guard,h.checked p a.left,h.checked q a.right⟩

lemma stay (a : MayStay M w) : MayStay M v := by
  obtain ⟨x,y,⟨hx,hy⟩,hp⟩ := a
  obtain ⟨x',hx',p⟩ := h.carry hx
  obtain ⟨y',hy',q⟩ := h.carry hy
  refine ⟨x',y',⟨hx',hy'⟩,fun a' => ?_⟩
  have e := h.symm.evidence p.symm q.symm a'
  exact (h.permit e.guard p q e.left e.right).mp (hp e)

lemma write (a : MayWrite M w) : MayWrite M v := by
  obtain ⟨x,y,u,z,⟨hx,hy⟩,⟨hu,hz⟩,a,he⟩ := a
  obtain ⟨x',hx',p⟩ := h.carry hx
  obtain ⟨y',hy',q⟩ := h.carry hy
  obtain ⟨u',hu',r⟩ := h.carry hu
  obtain ⟨z',hz',t⟩ := h.carry hz
  exact ⟨x',y',u',z',⟨hx',hy'⟩,⟨hu',hz'⟩,h.evidence p q a,
    h.edge a.guard p q r t a.left a.right he⟩

lemma answer (M : CPU Q R) : verdict M w = verdict M v := by
  have hw : MayWrite M w ↔ MayWrite M v := ⟨h.write,h.symm.write⟩
  have hs : MayStay M w ↔ MayStay M v := ⟨h.stay,h.symm.stay⟩
  simp only [verdict,hw,hs]

end Agree

/-- Choosing the value of a *finite* lookup table on unrealized profiles
is immaterial. Every realization gives the same value. -/
def table (M : CPU Q R) (s : Profile Q R) : Verdict :=
  if hs : ∃ w : Window Q R, Legal w ∧ observe w.env w.rom w.t = s
  then verdict M hs.choose else .reject

lemma table_ok (M : CPU Q R) (hw : Legal w) :
    table M (observe w.env w.rom w.t) = verdict M w := by
  have h : ∃ v : Window Q R, Legal v ∧ observe v.env v.rom v.t = observe w.env w.rom w.t :=
    ⟨w,hw,rfl⟩
  rw [table,dite_eq_left h]
  exact Agree.answer ⟨h.choose_spec.1,hw,h.choose_spec.2⟩ M

structure Verifier (M : CPU Q R) (B : ROM Q R) : Prop where
  loaded : B.Loaded
  run : ∀ E (t : Tape), Valid E B → t.Bounded E.N →
    Exec E B B.start t ((verdict M ⟨E,B,t⟩).out t)

theorem fixed_checker [DecidableEq R] (M : CPU Q R) : ∃ B, Verifier M B := by
  obtain ⟨B,hb,he⟩ := assemble (table M)
  refine ⟨B,hb,fun E t h ht => ?_⟩
  have hk := he E t
  unfold job at hk
  rw [table_ok M (w := ⟨E,B,t⟩) ⟨h,ht⟩] at hk
  exact hk

variable {E : Env Q R} {B : ROM Q R} {t : Tape}

/-- A transaction on a permitted input cannot reject. An arbitrary,
possibly stale proposal either leaves the tape alone or gives a genuine
equation and the corresponding new encoding. -/
lemma Verifier.forward (V : Verifier M B) (h : Valid E B) (ht : t.Bounded E.N)
    (a : Input ⟨E,B,t⟩ x y) (p : Permit M (E.up M) B x y) :
    Exec E B B.start t (some t) ∨
    ∃ u z, Edge (E.up M) B x y u z ∧ Input ⟨E,B,commit t⟩ u z ∧
      Exec E B B.start t (some (commit t)) := by
  have e := V.run E t h ht
  have s : MayStay M ⟨E,B,t⟩ := ⟨x,y,a,fun _ => p⟩
  by_cases hw : MayWrite M ⟨E,B,t⟩
  · rw [verdict,ite_eq_left hw] at e
    obtain ⟨x',y',u,z,i,o,_,he⟩ := hw
    obtain ⟨rfl,rfl⟩ := a.unique i
    exact .inr ⟨u,z,he,⟨Rep.commit o.1,Rep.commit o.2⟩,e⟩
  rw [verdict,ite_eq_right hw,ite_eq_left s] at e
  exact .inl e

/-- The effect on a certified generator. -/
lemma Verifier.transact (V : Verifier M B) (h : Valid E B) (ht : t.Bounded E.N)
    (a : Input ⟨E,B,t⟩ x y) (o : Output ⟨E,B,t⟩ u z)
    (ev : Evidence M ⟨E,B,t⟩ x y) (p : Edge (E.up M) B x y u z) :
    Exec E B B.start t (some (commit t)) := by
  have e := V.run E t h ht
  have s : MayWrite M ⟨E,B,t⟩ := ⟨x,y,u,z,a,o,ev,p⟩
  rw [verdict,ite_eq_left s] at e
  exact e

lemma Verifier.malformed (V : Verifier M B) (h : Valid E B) (ht : t.Bounded E.N)
    (a : ∀ x y, ¬Input ⟨E,B,t⟩ x y) : Exec E B B.start t none := by
  have e := V.run E t h ht
  have hn : ¬MayWrite M ⟨E,B,t⟩ := by rintro ⟨x,y,_,_,i,_⟩;exact a x y i
  have hs : ¬MayStay M ⟨E,B,t⟩ := by rintro ⟨x,y,i,_⟩;exact a x y i
  rw [verdict,ite_eq_right hn,ite_eq_right hs] at e
  exact e

lemma Verifier.bad (V : Verifier M B) (h : Valid E B) (ht : t.Bounded E.N)
    (a : Input ⟨E,B,t⟩ x y) (ev : Evidence M ⟨E,B,t⟩ x y)
    (no : ∀ u z, ¬ Output ⟨E,B,t⟩ u z)
    (p : ¬ Permit M (E.up M) B x y) : Exec E B B.start t none := by
  have e := V.run E t h ht
  have hn : ¬MayWrite M ⟨E,B,t⟩ := by rintro ⟨_,_,u,z,_,o,_⟩;exact no u z o
  have hs : ¬MayStay M ⟨E,B,t⟩ := by
    rintro ⟨x',y',i,g⟩
    obtain ⟨rfl,rfl⟩ := a.unique i
    exact p (g ev)
  rw [verdict,ite_eq_right hn,ite_eq_right hs] at e
  exact e

end
end PU2.Sim
