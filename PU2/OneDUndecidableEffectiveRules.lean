module

public import PU2.OneDUndecidableEffectiveDispatch

@[expose] public section


/-!
# Recognition of the directed quadratic generators

A recognizer tests two one-site cases, three slide modes and three
central changes. All witnesses in these tests have fixed finite domains.
In particular an arbitrary old data digit is never guessed.
-/
namespace PU2.Sim.Eff
open Register
noncomputable section

def slides (m : Mode) (x y u v : Letter) :=
  Adj x.j y.j ∧ x.role=m.flag ∧ m.Uses x.c ∧
    y=plain y.j m.after y.z ∧ u=plain x.j m.before x.z ∧ v=⟨y.j,m.flag,y.z,x.c⟩

def travels (x y u v : Letter) :=
  x=⟨63,.a,x.z,x.c⟩ ∧ y=plain 0 .q y.z ∧ u=plain 63 .p x.z ∧ v=⟨0,.r,y.z,x.c⟩

variable {Q R : Type}

def starts (B : ROM Q R) (x y u v : Letter) :=
  x=plain 63 .h x.z ∧ y=plain 0 .h y.z ∧ u=⟨63,.a,x.z,B.start⟩ ∧ v=plain 0 .q y.z

def finishes (B : ROM Q R) (x y u v : Letter) :=
  x=⟨63,.a,x.z,x.c⟩ ∧ y=plain 0 .q y.z ∧ u=plain 63 .h x.z ∧ v=plain 0 .h y.z ∧
    (B.line x.c.pc).head=.finish

variable [Fintype Q] [Fintype R] [DecidableEq Q]

lemma rule_iff (E : Env Q R) (B : ROM Q R) (x y u v : Letter) :
    Rule E B x y u v ↔
      (Adj x.j y.j ∧ Unary E B x u ∧ y=v) ∨ (Adj x.j y.j ∧ Unary E B y v ∧ x=u) ∨
      (∃ m : Mode, slides m x y u v) ∨ travels x y u v ∨
      starts B x y u v ∨ finishes B x y u v := by
  constructor
  · intro h
    cases h with
    | first ha he => exact .inl ⟨ha,he,rfl⟩
    | second ha he => exact .inr (.inl ⟨ha,he,rfl⟩)
    | move m i j ha c hc => exact .inr (.inr (.inl ⟨m,ha,rfl,hc,rfl,rfl,rfl⟩))
    | cross => exact .inr (.inr (.inr (.inl ⟨rfl,rfl,rfl,rfl⟩)))
    | launch => exact .inr (.inr (.inr (.inr (.inl ⟨rfl,rfl,rfl,rfl⟩))))
    | split _ _ _ h => exact .inr (.inr (.inr (.inr (.inr ⟨rfl,rfl,rfl,rfl,h⟩))))
  rintro (⟨ha,he,rfl⟩|⟨ha,he,rfl⟩|⟨m,ha,hx,hc,hy,hu,hv⟩|
    ⟨hx,hy,hu,hv⟩|⟨hx,hy,hu,hv⟩|⟨hx,hy,hu,hv,hf⟩)
  · exact .first ha he
  · exact .second ha he
  · have e : x = ⟨x.j,m.flag,x.z,x.c⟩ := by rw [← hx]
    rw [hu,hv,e,hy]
    exact .move _ _ _ ha _ hc _ _
  · rw [hu,hv,hx,hy]
    exact .cross _ _ _
  · rw [hu,hv,hx,hy]
    exact .launch _ _
  rw [hu,hv,hx,hy]
  exact .split _ _ _ hf

variable {α : Type} [Primcodable α] {x y u v : α → Letter} {e : α → ℕ}

namespace Fields

variable (hx : Fields x) (hy : Fields y) (hu : Fields u) (hv : Fields v)
include hx

lemma write (m : Role) (j : Site) (c : Control) :
    Fields (fun i => ⟨j,m,(x i).z,c⟩) :=
  ⟨.const _,.const _,hx.d,hx.p,.const c.pc,.const c.acc⟩

lemma passive (m : Role) : Fields (fun i => plain (x i).j m (x i).z) :=
  ⟨hx.j,.const _,hx.d,hx.p,.const _,.const _⟩

lemma send (hy : Fields y) (m : Role) :
    Fields (fun i => ⟨(y i).j,m,(y i).z,(x i).c⟩) :=
  ⟨hy.j,.const _,hy.d,hy.p,hx.pc,hx.acc⟩

lemma fix (hy : Fields y) (m : Role) (j : Site) :
    Fields (fun i => ⟨j,m,(y i).z,(x i).c⟩) :=
  ⟨.const _,.const _,hy.d,hy.p,hx.pc,hx.acc⟩

lemma uses (m : Mode) : PrimrecPred (fun i => m.Uses (x i).c) :=
  implies (trivialPred _) (hx.constant _)

include hy hu hv

lemma slide (m : Mode) : PrimrecPred fun i => slides m (x i) (y i) (u i) (v i) :=
  (hx.adj hy).and ((Primrec.eq.comp hx.role (.const m.flag)).and
    ((hx.uses m).and ((hy.eq (hy.passive m.after)).and
      ((hu.eq (hx.passive m.before)).and (hv.eq (hx.send hy m.flag))))))

lemma travel : PrimrecPred fun i => travels (x i) (y i) (u i) (v i) :=
  (hx.eq (hx.fix hx .a 63)).and ((hy.eq (hy.write .q 0 rest)).and
    ((hu.eq (hx.write .p 63 rest)).and (hv.eq (hx.fix hy .r 0))))

variable (A : Family Q R)

lemma launch : PrimrecPred fun i => starts A.rom (x i) (y i) (u i) (v i) :=
  (hx.eq (hx.write .h 63 rest)).and ((hy.eq (hy.write .h 0 rest)).and
    ((hu.eq (hx.write .a 63 A.rom.start)).and (hv.eq (hy.write .q 0 rest))))

lemma release : PrimrecPred fun i => finishes A.rom (x i) (y i) (u i) (v i) :=
  (hx.eq (hx.fix hx .a 63)).and ((hy.eq (hy.write .q 0 rest)).and
    ((hu.eq (hx.write .h 63 rest)).and ((hv.eq (hy.write .h 0 rest)).and
      (lookup A.correct.loaded hx.pc (fun _ l => l.head=.finish) (fun _ => trivialPred _)))))

variable [DecidableEq R]

lemma rule (he : Primrec e) :
    PrimrecPred fun i => Rule (A.start (e i)) A.rom (x i) (y i) (u i) (v i) := by
  have a := (hx.adj hy).and ((hx.unary A hu he).and (hy.eq hv))
  have b := (hx.adj hy).and ((hy.unary A hv he).and (hx.eq hu))
  have m : PrimrecPred fun i => ∃ m, slides m (x i) (y i) (u i) (v i) :=
    finiteEx (hx.slide hy hu hv)
  have l := hx.travel hy hu hv
  have s := hx.launch hy hu hv A
  have f := hx.release hy hu hv A
  exact (a.or (b.or (m.or (l.or (s.or f))))).of_eq fun _ => (rule_iff ..).symm

lemma edge (he : Primrec e) :
    PrimrecPred fun i => Edge (A.start (e i)) A.rom (x i) (y i) (u i) (v i) := by
  have hn := A.radix_prim.comp he
  have a := (hx.bounded hn).and ((hy.bounded hn).and
    ((hu.bounded hn).and ((hv.bounded hn).and (hx.rule hy hu hv A he))))
  apply a.of_eq
  intro i
  exact ⟨fun ⟨a,b,c,d,h⟩ => ⟨a,b,c,d,h⟩,fun h => ⟨h.a,h.b,h.a',h.b',h.step⟩⟩

end Fields
end
end PU2.Sim.Eff
