module

public import PU2.OneDUndecidableFiniteLaw

@[expose] public section


/-!
# Exact integer Gram realization of the local presentation

A row is specified by a positive coordinate and an optional negative
coordinate. The list contains one row for every ban and every directed
generator. Duplicate or zero rows are harmless, since we use the exact
kernel characterization of the sum of rank-one terms.
-/
namespace PU2.Sim
open Register MatchLift Matrix
open scoped ComplexOrder
noncomputable section
open scoped Classical

abbrev Row := Index × Option Index

variable {d : ℕ}

def basis (d : ℕ) (i : Index) : TwoQudit d :=
  fun p => if number p = i then 1 else 0

def vec (d : ℕ) (r : Row) : TwoQudit d :=
  match r.2 with
  | none => basis d r.1
  | some q => basis d r.1 - basis d q

def gram (d : ℕ) (l : List Row) : TwoQuditOp d :=
  sumRankOneOpQ fun i : Fin l.length => vec d (l.get i)

theorem gram_psd (d : ℕ) (l : List Row) : (gram d l).PosSemidef :=
  posSemidef_sumRankOneOpQ _

lemma basis_dot (p : IndexD d) (v : TwoQudit d) : star (basis d (number p)) ⬝ᵥ v = v p := by
  simp [dotProduct,basis,number_injective.eq_iff]

lemma vec_zero (p : IndexD d) (v : TwoQudit d) :
    star (vec d (number p,none)) ⬝ᵥ v = v p := basis_dot _ _

lemma vec_diff (p q : IndexD d) (v : TwoQudit d) :
    star (vec d (number p,some (number q))) ⬝ᵥ v = v p - v q := by
  change star (basis d (number p) - basis d (number q)) ⬝ᵥ v = _
  rw [star_sub,sub_dotProduct,basis_dot,basis_dot]

theorem mem_gram (l : List Row) (v : TwoQudit d) :
    v ∈ opKerQ (gram d l) ↔ ∀ r ∈ l, star (vec d r) ⬝ᵥ v = 0 := by
  rw [gram,mem_opKerQ_sumRankOneOpQ_iff]
  constructor
  · intro h r hr
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
    exact h i
  exact fun h i => h _ (List.get_mem l i)

/-- This routine is defined on unbounded natural indices. The loops are
the only place at which the physical dimension is used. -/
def rows (d : ℕ) (ban : Index → Prop) (edge : Index → Index → Prop) : List Row :=
  (pairs d).flatMap (fun p => if ban p then [(p,none)] else []) ++
  (pairs d).flatMap (fun p => (pairs d).flatMap (fun q =>
    if edge p q then [(p,some q)] else []))

lemma mem_pair_num (p : IndexD d) : number p ∈ pairs d :=
  mem_pairs.mpr ⟨p.1.isLt,p.2.isLt⟩

lemma exists_pair_num {p : Index} (h : p ∈ pairs d) : ∃ q : IndexD d, number q=p :=
  ⟨(⟨p.1,(mem_pairs.mp h).1⟩,⟨p.2,(mem_pairs.mp h).2⟩),rfl⟩

lemma rows_mem (ban : Index → Prop) (edge : Index → Index → Prop) (r : Row) :
    r ∈ rows d ban edge ↔
      (∃ p : IndexD d, ban (number p) ∧ r=(number p,none)) ∨
      (∃ p q : IndexD d, edge (number p) (number q) ∧ r=(number p,some (number q))) := by
  simp only [rows,List.mem_append,List.mem_flatMap]
  constructor
  · rintro (⟨a,ha,h⟩|⟨a,ha,b,hb,h⟩)
    · obtain ⟨p,rfl⟩ := exists_pair_num ha
      split at h
      · exact .inl ⟨p,by assumption,List.mem_singleton.mp h⟩
      simp at h
    obtain ⟨p,rfl⟩ := exists_pair_num ha
    obtain ⟨q,rfl⟩ := exists_pair_num hb
    split at h
    · exact .inr ⟨p,q,by assumption,List.mem_singleton.mp h⟩
    simp at h
  rintro (⟨p,hp,rfl⟩|⟨p,q,hp,rfl⟩)
  · exact .inl ⟨_,mem_pair_num p,by simp [hp]⟩
  exact .inr ⟨_,mem_pair_num p,_,mem_pair_num q,by simp [hp]⟩

lemma rows_correct (ban : Index → Prop) (edge : Index → Index → Prop) (v : TwoQudit d) :
    v ∈ opKerQ (gram d (rows d ban edge)) ↔
      (∀ p, ban (number p) → v p=0) ∧
      (∀ p q, edge (number p) (number q) → v p=v q) := by
  simp only [mem_gram,rows_mem]
  constructor
  · intro h
    exact ⟨fun p hp => (vec_zero p v).symm.trans (h _ (.inl ⟨p,hp,rfl⟩)),
      fun p q hp => sub_eq_zero.mp ((vec_diff p q v).symm.trans (h _ (.inr ⟨p,q,hp,rfl⟩)))⟩
  rintro ⟨hz,he⟩ r (⟨p,hp,rfl⟩|⟨p,q,hpq,rfl⟩)
  · exact (vec_zero p v).trans (hz _ hp)
  exact (vec_diff p q v).trans (sub_eq_zero.mpr (he _ _ hpq))

namespace Family

variable {Q R : Type} [Fintype Q] [Fintype R] [DecidableEq Q] [DecidableEq R] (A : Family Q R)

def ban (e : ℕ) := forbidden A.cpu (A.start e) A.rom (label (A.radix e))
def edge (e : ℕ) := generator (A.start e) A.rom (label (A.radix e))

def presentation (e : ℕ) := rows (A.dimension e) (A.ban e) (A.edge e)

def interaction (e : ℕ) : TwoQuditOp (A.dimension e) :=
  gram (A.dimension e) (A.presentation e)

theorem psd (e : ℕ) : (A.interaction e).PosSemidef := gram_psd _ _

theorem implements (e : ℕ) :
    Implements (A.interaction e) A.cpu (A.start e) A.rom (label (A.radix e)) :=
  fun v => rows_correct _ _ v

theorem positive (e : ℕ) : (ofOp (A.interaction e)).Positive :=
  implements_positive (A.implements e)

theorem interaction_iff (e n : ℕ) :
    IsFF1DOpenQ (A.interaction e) n ↔ Live A.cpu (A.start e) A.rom n :=
  implements_open (A.implements e) (complete_label _) (A.radix_pos _) (A.dim_pos _) n

theorem all_iff (e : ℕ) :
    (∀ n, IsFF1DOpenQ (A.interaction e) n) ↔ A.Whole e :=
  forall_congr' (A.interaction_iff e)

theorem interaction_cut (e t : ℕ) :
    IsFF1DOpenQ (A.interaction e) (last t) ∧ ¬IsFF1DOpenQ (A.interaction e) (last t+1) ↔
      A.First e t := by
  rw [interaction_iff,interaction_iff]
  exact A.exact_iff e t

end Family
end
end PU2.Sim
