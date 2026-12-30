module

public import PU2.QutritRank3G10PlateauEnds

@[expose] public section


/-!
# The tail count in both orientations of the square test

The parameter k is the first index from which pure quotient columns
avoid branching. In the unbranched case k=m. At height one k=m+2.
The two budgets have the same form. They force a two by the
penultimate pair of transitions. At final dimension two they force
it one step earlier.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module
variable {k N j i : ℕ}

structure Run (h : TwoQuditOp 3) (m k N : ℕ) : Prop where
  base : FinCase h
  hp : NoPred h
  last : Last h N
  big : 14 ≤ N
  start : 2 ≤ m
  order : m ≤ k
  space : k+6 ≤ N
  zero : dim h m = 0
  cap : hilb h m + m + 2*k ≤ 38
  regular : ∀ z, D h m z = ⊥ → ∀ i, k ≤ i → (rho h z i).RegularAt h

namespace Run

theorem plain (A : FinCase h) (hp : NoPred h) (hs : NoSucc h)
    (H : Last h N) (hn : 14 ≤ N) (hd : dim h 7 = 0) (hh : hilb h 7 ≤ 17) :
    Run h 7 7 N :=
  ⟨A,hp,H,hn,by decide,by decide,by omega,hd,by omega,
    fun _ _ _ _ => Band.regular_of_unique hs _⟩

theorem height_one (A : FinCase h) (hp : NoPred h) (hb : HeightBound h 1)
    (H : Last h N) (hn : 14 ≤ N) (hd : dim h 6 = 0) (hh : hilb h 6 ≤ 16) :
    Run h 6 8 N :=
  ⟨A,hp,H,hn,by decide,by decide,by omega,hd,by omega,
    fun _ he _ hi => rho_regular hp hb (by decide) he (by omega)⟩

variable (R : Run h m k N)
include R

lemma add (hi : m ≤ i) : diff h i + hilb h (i+1) = hilb h i :=
  diff_add R.start R.zero hi

lemma pos (hi : m ≤ i) (hl : i ≤ N) : 0 < diff h i :=
  diff_positive R.base R.start R.zero hi (R.last.before hl)

lemma end_eq : diff h N = hilb h N := by
  rw [diff,R.last.after (Nat.lt_succ_self _),Nat.sub_zero]

lemma penultimate : 3 ≤ hilb h (N-1) := last_three_sub R.base R.hp R.big R.last.alive

lemma one_next (hi : k < i) (he : diff h i = 1) : diff h (i+1) ≤ 1 := by
  obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
  obtain ⟨z,hz⟩ := (dim_zero_iff _ _).mp R.zero
  have ho := R.order
  rw [diff_eq (by have := R.start; omega) (D_vanish_of_le h R.start
    (by omega : m ≤ j+1) hz)] at he
  rw [diff_eq (by have := R.start; omega) (D_vanish_of_le h R.start (by omega) hz)]
  exact (rho_join h z j).same_line R.hp (rho_detect R.start hz (by omega))
    (R.regular _ hz j (by omega)) (rho_detect R.start hz (by omega)) he

lemma no_jump : NoLaterJump h k :=
  fun _ hi hj => (by decide : ¬ 2 ≤ 1) (hj.2.trans (R.one_next hi hj.1))

lemma count : TailCount h m k N :=
  ⟨R.base,R.start,R.zero,R.order,by have := R.space; omega,R.last,
    R.base.guard R.hp R.last R.big,R.no_jump⟩

lemma middle (hi : k < i) (hl : i < N) : 2 ≤ diff h i := by
  by_contra! hm
  have ho := R.order
  have ht := R.pos (by omega : m ≤ i) hl.le
  have he := R.count.propagate hi (by omega) hl.le le_rfl
  rw [R.end_eq] at he
  have hh := R.count.propagate hi (by omega) (by omega : i ≤ N-1) (by omega)
  have hx := R.add (by omega : m ≤ N-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at hx
  have hu := R.penultimate
  omega

lemma two_next (hi : k+2 ≤ i) (he : diff h i = 2) : diff h (i+1) ≤ 2 := by
  obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2,by omega⟩
  obtain ⟨z,hz⟩ := (dim_zero_iff _ _).mp R.zero
  have ho := R.order
  exact diff_two_states R.base R.hp R.start hz (by omega)
    (R.regular _ hz j (by omega)) (R.regular _ hz _ (by omega)) he

lemma persist (hi : k+2 ≤ i) (he : diff h i = 2) (hj : i ≤ j) (hl : j < N) :
    diff h j = 2 := by
  induction j, hj using Nat.le_induction with
  | base => exact he
  | succ j hj ih =>
    exact le_antisymm (R.two_next (by omega) (ih (by omega)))
      (R.middle (by omega) hl)

lemma before : hilb h (k+2) + 3*k ≤ 35 := by
  have ho := R.order
  have hs := R.space
  have ht := hilb_tail R.base R.start R.zero (by omega : m ≤ k+1) (R.last.before (by omega))
  have hd := R.middle (by omega : k < k+1) (by omega)
  have ha := R.add (by omega : m ≤ k+1)
  have hcap := R.cap
  change diff h (k+1) + hilb h (k+2) = _ at ha
  omega

lemma three_cost (hi : k+2 ≤ i) (hl : i < N)
    (hne : diff h i ≠ 2) :
    hilb h (i+1) + 3 * (i+1-(k+2)) ≤ hilb h (k+2) := by
  have ho := R.order
  have all (j : ℕ) (hj : k+2 ≤ j) (hle : j ≤ i) : 3 ≤ diff h j := by
    have ht := R.middle (by omega : k < j) (by omega)
    exact Nat.lt_of_le_of_ne ht (fun he => hne (R.persist hj he.symm hle hl))
  have aux (j : ℕ) (hj : k+2 ≤ j) (hle : j ≤ i+1) :
      hilb h j + 3 * (j-(k+2)) ≤ hilb h (k+2) := by
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      have ht := all j hj (by omega)
      have hh := R.add (by omega : m ≤ j)
      specialize ih (by omega)
      omega
  exact aux _ (by omega) le_rfl

lemma forced (hi : k+2 ≤ i) (hl : i < N) (he : 3*N ≤ hilb h (i+1) + 3*(i+1)) :
    diff h i = 2 := by
  by_contra hn
  have ht := R.three_cost hi hl hn
  have hb := R.before
  have hn' := R.big
  omega

lemma two_back : diff h (N-2) = 2 := by
  have hs := R.space
  have hh := R.penultimate
  apply R.forced (by omega) (by omega)
  rw [show N-2+1 = N-1 by omega]
  omega

lemma one_back : diff h (N-1) = 2 := by
  have hs := R.space
  exact R.persist (by omega) R.two_back (by omega) (by omega)

lemma small_end : hilb h N = 1 ∨ hilb h N = 2 := by
  have hs := R.space
  have ht := R.two_next (by omega) R.one_back
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N),R.end_eq] at ht
  have hh := hilb_positive.mpr R.last.alive
  omega

lemma last_sizes :
    hilb h (N-1) = 2 + hilb h N ∧ hilb h (N-2) = 4 + hilb h N := by
  have hs := R.space
  have ho := R.order
  have h₁ := R.add (by omega : m ≤ N-1)
  have h₂ := R.add (by omega : m ≤ N-2)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N),R.one_back] at h₁
  rw [show N-2+1 = N-1 by omega,R.two_back] at h₂
  omega

lemma three_back (he : hilb h N = 2) : diff h (N-3) = 2 := by
  have hs := R.space
  have hh := R.last_sizes.2
  apply R.forced (by omega) (by omega)
  rw [show N-3+1 = N-2 by omega]
  omega

end Run


end
end G10
end QR3
end PU2
