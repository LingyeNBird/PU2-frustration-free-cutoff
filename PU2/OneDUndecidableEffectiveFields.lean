module

public import PU2.OneDUndecidableEnumeration

@[expose] public section


/-!
# Primitive recursiveness of finite observations

A space of test inputs can include the machine input and any tuple of
candidate site numbers. The proof is uniform in that space. Neither the
radix nor a register value is bounded by a constant. The instruction
image, in contrast, has a fixed finite address range.
-/
namespace PU2.Sim.Eff
open Register
noncomputable section
open scoped Classical

variable {α β γ : Type} [Primcodable α]

lemma trivialPred (p : Prop) : PrimrecPred (fun _ : α => p) :=
  (primrecPred_iff_primrec_decide).mpr (.const _)

lemma implies {p q : α → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred (fun i => p i → q i) :=
  (hp.not.or hq).of_eq fun _ => or_iff_not_imp_left.trans (by simp)

lemma finite [Finite β] [Primcodable β] {f : α → β} (hf : Primrec f) (p : β → Prop) :
    PrimrecPred (fun i => p (f i)) := by
  have h : PrimrecPred p := primrecPred_iff_primrec_decide.mpr (Primrec.dom_finite _)
  exact h.comp hf

lemma finiteEx [Fintype β] {p : α → β → Prop} (h : ∀ b, PrimrecPred (fun i => p i b)) :
    PrimrecPred (fun i => ∃ b, p i b) := by
  suffices ∀ l : List β, PrimrecPred fun i => ∃ b ∈ l, p i b by
    simpa using this Finset.univ.toList
  intro l
  induction l with
  | nil => simpa using (trivialPred (α := α) False)
  | cons b l ih =>
    exact ((h b).or ih).of_eq (fun i => by simp)

lemma bounded_choice {f : α → ℕ} (hf : Primrec f)
    {p : α → ℕ → Prop} (h : ∀ j, PrimrecPred fun i => p i j) (n : ℕ) :
    PrimrecPred (fun i => p i (min (f i) n)) := by
  have hm := Primrec.nat_min.comp hf (.const n)
  have e : PrimrecPred (fun i => ∃ j : Fin (n+1), min (f i) n = j.val ∧ p i j.val) :=
    finiteEx (fun j => (Primrec.eq.comp hm (.const j.val)).and (h _))
  refine e.of_eq (fun i => ⟨?_,fun hh => ⟨⟨min (f i) n,by omega⟩,rfl,hh⟩⟩)
  rintro ⟨j,hj,hp⟩
  rwa [hj]

variable {Q R : Type} [Fintype Q] [Fintype R] {B : ROM Q R}

lemma lookup (h : B.Loaded) {f : α → ℕ} (hf : Primrec f) (p : α → Line Q R → Prop)
    (hp : ∀ l, PrimrecPred fun i => p i l) :
    PrimrecPred (fun i => p i (B.line (f i))) := by
  apply (bounded_choice hf (p := fun i j => p i (B.line j))
    (fun _ => hp _) (B.root+1)).of_eq
  intro i
  by_cases he : f i ≤ B.root+1
  · rw [min_eq_left he]
  rw [min_eq_right (by omega : B.root+1 ≤ f i),h.tail _ (by omega),h.tail (f i) (by omega)]

scoped instance rolePrim : Primcodable Role := Primcodable.ofEquiv (Fin 7) roles

/-- Primitive recursive projections of a prospective letter. -/
structure Fields (x : α → Letter) : Prop where
  j : Primrec (fun i => (x i).j)
  role : Primrec (fun i => (x i).role)
  d : Primrec (fun i => (x i).z.d)
  p : Primrec (fun i => (x i).z.p)
  pc : Primrec (fun i => (x i).c.pc)
  acc : Primrec (fun i => (x i).c.acc)

variable {x y : α → Letter} {e : α → ℕ}

namespace Fields

lemma label {N j : α → ℕ} (hN : Primrec N) (hj : Primrec j) :
    Fields (fun i => Sim.label (N i) (j i)) := by
  have a := prim_raw.comp hN hj
  have b := Primrec.fst.comp a
  have c := Primrec.fst.comp (Primrec.snd.comp a)
  have d := Primrec.snd.comp (Primrec.snd.comp a)
  have u : Primrec roles.symm := Primrec.dom_finite _
  exact ⟨Primrec.fst.comp b,u.comp (Primrec.snd.comp b),
    Primrec.fst.comp c,Primrec.snd.comp c,Primrec.fst.comp d,Primrec.snd.comp d⟩

variable (h : Fields x)
include h

lemma data (s : Bool) : Primrec (fun i => (x i).z.get s) := by
  cases s
  · exact h.d
  exact h.p

lemma cell (k : Fields y) : PrimrecPred fun i => (x i).z=(y i).z := by
  apply ((Primrec.eq.comp h.d k.d).and (Primrec.eq.comp h.p k.p)).of_eq
  intro i;cases (x i).z;cases (y i).z;simp

lemma control (k : Fields y) : PrimrecPred fun i => (x i).c=(y i).c := by
  apply ((Primrec.eq.comp h.pc k.pc).and (Primrec.eq.comp h.acc k.acc)).of_eq
  intro i;cases (x i).c;cases (y i).c;simp

lemma constant (c : Control) : PrimrecPred fun i => (x i).c=c := by
  apply ((Primrec.eq.comp h.pc (.const c.pc)).and (Primrec.eq.comp h.acc (.const c.acc))).of_eq
  intro i;cases (x i).c;cases c;simp

lemma eq (k : Fields y) : PrimrecPred fun i => x i=y i := by
  apply ((Primrec.eq.comp h.j k.j).and
    ((Primrec.eq.comp h.role k.role).and ((h.cell k).and (h.control k)))).of_eq
  intro i;cases x i;cases y i;simp

lemma adj (k : Fields y) : PrimrecPred fun i => Adj (x i).j (y i).j :=
  Primrec.eq.comp (Primrec.nat_add.comp (Primrec.fin_val.comp h.j) (.const 1))
    (Primrec.fin_val.comp k.j)

lemma active : PrimrecPred fun i => (x i).role.active := finite h.role Role.active

lemma bounded (he : Primrec e) : PrimrecPred fun i => (x i).Bounded (e i) :=
  ((Primrec.nat_lt.comp h.d he).and (Primrec.nat_lt.comp h.p he)).and
    ((Primrec.nat_lt.comp h.pc he).and (Primrec.nat_lt.comp h.acc he))

lemma sane : PrimrecPred fun i => Sane (x i) :=
  (implies h.active.not (h.constant rest)).and
    (finite (h.j.pair h.role) fun a =>
      (a.1=0 → a.2≠.d) ∧ (a.1=63 → a.2≠.e))

lemma shape (k : Fields y) : PrimrecPred fun i => Shape (x i) (y i) :=
  finite ((h.j.pair h.role).pair (k.j.pair k.role)) fun a =>
    (Adj a.1.1 a.2.1 ∧ a.1.2.right=a.2.2.left) ∨
    (a.1.1=63 ∧ a.2.1=0 ∧ join a.1.2.right a.2.2.left)

lemma sound (hb : B.Loaded) : PrimrecPred fun i => Sound B (x i) :=
  implies h.active (lookup hb h.pc (fun _ l => l.head ≠ .trap) (fun _ => trivialPred _))

variable [DecidableEq Q] [DecidableEq R] (A : Family Q R)

lemma permit (k : Fields y) (he : Primrec e) :
    PrimrecPred fun i => Permit A.cpu (A.start (e i)) A.rom (x i) (y i) := by
  have hn := A.radix_prim.comp he
  exact (trivialPred (A.cpu.halt A.cpu.entry=false)).and
    ((h.bounded hn).and ((k.bounded hn).and (h.sane.and
      (k.sane.and ((h.shape k).and ((h.sound A.correct.loaded).and
        (k.sound A.correct.loaded)))))))

end Fields
end
end PU2.Sim.Eff
