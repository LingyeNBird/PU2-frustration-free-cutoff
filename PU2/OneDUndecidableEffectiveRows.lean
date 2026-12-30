module

public import PU2.OneDUndecidableGram
public import PU2.OneDUndecidableEffectiveRules

@[expose] public section


/-!
# Effective construction of every row

The input varies over all natural numbers. The address space of the ROM
is fixed, while the outer enumerations vary with the physical dimension.
We generate the actual row list, including all equalities, by bounded loops.
-/
namespace PU2.Sim
open Register Eff
noncomputable section
open scoped Classical

namespace Family

variable {Q R : Type} [Fintype Q] [Fintype R] [DecidableEq Q] [DecidableEq R]
  (A : Family Q R) {α : Type} [Primcodable α] {e : α → ℕ} {p q : α → Index}

lemma prim_ban (he : Primrec e) (hp : Primrec p) :
    PrimrecPred (fun i => A.ban (e i) (p i)) := by
  have hn := A.radix_prim.comp he
  have a := Fields.label hn (Primrec.fst.comp hp)
  have b := Fields.label hn (Primrec.snd.comp hp)
  exact (a.permit A b he).not

lemma prim_edge (he : Primrec e) (hp : Primrec p) (hq : Primrec q) :
    PrimrecPred (fun i => A.edge (e i) (p i) (q i)) := by
  have hn := A.radix_prim.comp he
  have a := Fields.label hn (Primrec.fst.comp hp)
  have b := Fields.label hn (Primrec.snd.comp hp)
  have u := Fields.label hn (Primrec.fst.comp hq)
  have v := Fields.label hn (Primrec.snd.comp hq)
  exact a.edge b u v A he

lemma prim_zero_rows : Primrec fun e =>
    (pairs (A.dimension e)).flatMap (fun p =>
      if A.ban e p then [(p,(none : Option Index))] else []) := by
  have h : Primrec fun a : ℕ × Index =>
      if A.ban a.1 a.2 then [(a.2,(none : Option Index))] else [] :=
    Primrec.ite (A.prim_ban .fst .snd)
      (Primrec.list_cons.comp (Primrec.snd.pair (.const _)) (.const [])) (.const [])
  exact Primrec.list_flatMap (prim_pairs.comp A.dimension_prim) h.to₂

lemma prim_equal_rows : Primrec fun e =>
    (pairs (A.dimension e)).flatMap (fun p =>
      (pairs (A.dimension e)).flatMap (fun q =>
        if A.edge e p q then [(p,some q)] else [])) := by
  have h : Primrec fun a : (ℕ × Index) × Index =>
      if A.edge a.1.1 a.1.2 a.2 then [(a.1.2,some a.2)] else [] :=
    Primrec.ite (A.prim_edge (Primrec.fst.comp .fst) (Primrec.snd.comp .fst) .snd)
      (Primrec.list_cons.comp ((Primrec.snd.comp .fst).pair
        (Primrec.option_some.comp .snd)) (.const [])) (.const [])
  have h' : Primrec fun a : ℕ × Index =>
      (pairs (A.dimension a.1)).flatMap (fun q =>
        if A.edge a.1 a.2 q then [(a.2,some q)] else []) :=
    Primrec.list_flatMap ((prim_pairs.comp A.dimension_prim).comp .fst) h.to₂
  exact Primrec.list_flatMap (prim_pairs.comp A.dimension_prim) h'.to₂

theorem prim_presentation : Primrec A.presentation :=
  Primrec.list_append.comp A.prim_zero_rows A.prim_equal_rows

theorem prim_gram_data : Primrec (fun e => (A.dimension e,A.presentation e)) :=
  A.dimension_prim.pair A.prim_presentation

end Family
end
end PU2.Sim
