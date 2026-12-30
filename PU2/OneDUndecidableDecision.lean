module

public import PU2.OneDUndecidableEffectiveMatrix

@[expose] public section


/-!
# Decision and recognition with a promise of integer PSD input

Reduction from Mathlib's complement of the halting problem. It applies
even to algorithms allowed arbitrary behavior on malformed tables and
on matrices outside the PSD cone.
-/
namespace PU2.Sim
open Register Nat.Partrec Nat.Partrec.Code Denumerable Encodable
open scoped ComplexOrder
noncomputable section

def Promise (x : Dense) := x.Valid ∧ x.read.PosSemidef

def InfiniteFF (x : Dense) := ∀ n, IsFF1DOpenQ x.read n

def AllOpen (x : Dense) := Promise x ∧ InfiniteFF x

/-- A primitive recursive many-one reduction with a promise on every
output. Each instance includes the complete d² by d² integer table. -/
theorem reduction :
    ∃ F : Code → Dense, Primrec F ∧ ∀ c, Promise (F c) ∧
      (InfiniteFF (F c) ↔ ¬(eval c 0).Dom) := by
  obtain ⟨p,hp⟩ := scanner
  let A := machine p
  refine ⟨fun c => A.matrixCode (encode c),A.prim_matrixCode.comp Primrec.encode,
    fun c => ⟨⟨A.valid_matrixCode _,A.psd_matrixCode _⟩,?_⟩⟩
  rw [InfiniteFF,A.code_iff]
  change (machine p).Whole _ ↔ _
  rw [machine_whole,hp.halts_iff,ofNat_encode]

/-- Recognition, allowing any extension off the promise, is impossible. -/
theorem no_recognizer {P : Dense → Prop}
    (he : ∀ x, Promise x → (P x ↔ InfiniteFF x)) : ¬REPred P := by
  obtain ⟨F,hF,h⟩ := reduction
  intro hr
  apply ComputablePred.halting_problem_not_re 0
  have ht : REPred fun c => P (F c) := by
    unfold REPred at *
    exact hr.comp hF.to_comp
  exact ht.of_eq (fun c => (he _ (h c).1).trans (h c).2)

theorem no_total_decider {P : Dense → Prop}
    (he : ∀ x, Promise x → (P x ↔ InfiniteFF x)) : ¬ComputablePred P :=
  fun h => no_recognizer he h.to_re

theorem all_open_not_re : ¬REPred AllOpen :=
  no_recognizer (P := AllOpen) fun _ h => and_iff_right h

/-- No partial recursive Boolean program can be both total and correct
on the promised inputs. It need not return on any other input. -/
theorem no_partial_decider :
    ¬ ∃ F : Dense →. Bool, Partrec F ∧
      ∀ x, Promise x → (F x).Dom ∧ (true ∈ F x ↔ InfiniteFF x) := by
  rintro ⟨G,hG,hg⟩
  obtain ⟨F,hF,h⟩ := reduction
  have ht (c : Code) := (hg (F c) (h c).1).1
  let g (c : Code) := (G (F c)).get (ht c)
  have hmem (c) : g c ∈ G (F c) := Part.get_mem _
  have hc : Computable g := (hG.comp hF.to_comp).of_eq_tot hmem
  apply ComputablePred.halting_problem_not_re 0
  have hb : ComputablePred fun c => (g c : Prop) :=
    ComputablePred.computable_iff.mpr ⟨g,hc,rfl⟩
  refine hb.to_re.of_eq fun c => ?_
  rw [← (h c).2,← (hg (F c) (h c).1).2]
  exact ⟨fun he => he ▸ hmem c,fun he => Part.mem_unique (hmem c) he⟩

/-- The same statement on a single natural-number code, using the
standard Mathlib encoding of products and lists. -/
theorem no_encoded_recognizer {P : ℕ → Prop}
    (he : ∀ x, Promise x → (P (encode x) ↔ InfiniteFF x)) : ¬REPred P := by
  intro hr
  apply no_recognizer (P := fun x => P (encode x)) he
  unfold REPred at *
  exact hr.comp Computable.encode

end
end PU2.Sim
