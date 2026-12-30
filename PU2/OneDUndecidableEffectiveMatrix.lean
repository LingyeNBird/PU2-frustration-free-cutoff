module

public import PU2.OneDUndecidableDense
public import PU2.OneDUndecidableEffectiveRows

@[expose] public section


/-!
# Computing the full integer table of the interaction

The construction emits a conventional square table. Both the number of rows and
the number of summands in each entry depend on the input.
-/
namespace PU2.Sim
open scoped ComplexOrder
noncomputable section

variable {α : Type} [Primcodable α] {r : α → Row} {p q : α → Index}
    {d a b : α → ℕ} {l : α → List Row}

lemma prim_pos (hr : Primrec r) (hp : Primrec p) :
    Primrec (fun i => pos (r i) (p i)) :=
  Primrec.ite (Primrec.eq.comp hp (Primrec.fst.comp hr)) (.const _) (.const _)

lemma prim_neg (hr : Primrec r) (hp : Primrec p) :
    Primrec (fun i => neg (r i) (p i)) :=
  Primrec.ite (Primrec.eq.comp (Primrec.option_some.comp hp) (Primrec.snd.comp hr))
    (.const _) (.const _)

lemma prim_plus (hp : Primrec p) (hq : Primrec q) (hr : Primrec r) :
    Primrec (fun i => plus (p i) (q i) (r i)) :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (prim_pos hr hp) (prim_pos hr hq))
    (Primrec.nat_mul.comp (prim_neg hr hp) (prim_neg hr hq))

lemma prim_minus (hp : Primrec p) (hq : Primrec q) (hr : Primrec r) :
    Primrec (fun i => minus (p i) (q i) (r i)) :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (prim_pos hr hp) (prim_neg hr hq))
    (Primrec.nat_mul.comp (prim_neg hr hp) (prim_pos hr hq))

lemma prim_reduced (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun i => reduced (a i) (b i)) :=
  (Primrec.nat_sub.comp ha hb).pair (Primrec.nat_sub.comp hb ha)

lemma prim_entry (hl : Primrec l) (hp : Primrec p) (hq : Primrec q) :
    Primrec (fun i => entry (l i) (p i) (q i)) := by
  have h1 : Primrec fun t : α × Row => plus (p t.1) (q t.1) t.2 :=
    prim_plus (hp.comp .fst) (hq.comp .fst) .snd
  have h2 : Primrec fun t : α × Row => minus (p t.1) (q t.1) t.2 :=
    prim_minus (hp.comp .fst) (hq.comp .fst) .snd
  exact prim_reduced (Primrec.list_sum (Primrec.list_map hl h1.to₂))
    (Primrec.list_sum (Primrec.list_map hl h2.to₂))

namespace Dense

lemma prim_coords (hd : Primrec d) (ha : Primrec a) :
    Primrec (fun i => coords (d i) (a i)) :=
  (Primrec.nat_div.comp ha hd).pair (Primrec.nat_mod.comp ha hd)

lemma prim_build (hd : Primrec d) (hl : Primrec l) :
    Primrec (fun i => build (d i) (l i)) := by
  have hr := Primrec.list_range.comp (Primrec.nat_mul.comp hd hd)
  have he : Primrec fun t : (α × ℕ) × ℕ =>
      entry (l t.1.1) (coords (d t.1.1) t.1.2) (coords (d t.1.1) t.2) :=
    prim_entry (hl.comp (Primrec.fst.comp .fst))
      (prim_coords (hd.comp (Primrec.fst.comp .fst)) (Primrec.snd.comp .fst))
      (prim_coords (hd.comp (Primrec.fst.comp .fst)) .snd)
  have he' : Primrec fun t : α × ℕ =>
      (List.range (d t.1 * d t.1)).map (fun j =>
        entry (l t.1) (coords (d t.1) t.2) (coords (d t.1) j)) :=
    Primrec.list_map (hr.comp .fst) he.to₂
  exact hd.pair (Primrec.list_map hr he'.to₂)

end Dense

namespace Family

variable {Q R : Type} [Fintype Q] [Fintype R] [DecidableEq Q] [DecidableEq R]
  (A : Family Q R)

def matrixCode (e : ℕ) : Dense :=
  Dense.build (A.dimension e) (A.presentation e)

theorem prim_matrixCode : Primrec A.matrixCode :=
  Dense.prim_build A.dimension_prim A.prim_presentation

theorem valid_matrixCode (e : ℕ) : (A.matrixCode e).Valid :=
  Dense.valid_build _ _

theorem read_matrixCode (e : ℕ) : (A.matrixCode e).read = A.interaction e :=
  Dense.read_build _ _

lemma psd_matrixCode (e : ℕ) : (A.matrixCode e).read.PosSemidef := by
  rw [A.read_matrixCode]
  exact A.psd e

lemma code_iff (e : ℕ) : (∀ n, IsFF1DOpenQ (A.matrixCode e).read n) ↔ A.Whole e := by
  rw [A.read_matrixCode]
  exact A.all_iff e

/-- Uniformity includes the entries, their dimensions and validity, and
the exact behavior at every length. -/
theorem realization : Primrec A.matrixCode ∧ ∀ e,
    (A.matrixCode e).Valid ∧ (A.matrixCode e).read.PosSemidef ∧
    (∀ n, IsFF1DOpenQ (A.matrixCode e).read n ↔ Live A.cpu (A.start e) A.rom n) := by
  refine ⟨A.prim_matrixCode,fun e => ⟨A.valid_matrixCode e,A.psd_matrixCode e,?_⟩⟩
  intro n
  rw [A.read_matrixCode]
  exact A.interaction_iff _ _

end Family
end
end PU2.Sim
