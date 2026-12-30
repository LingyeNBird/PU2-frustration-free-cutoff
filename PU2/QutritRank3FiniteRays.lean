module

public import PU2.QutritRank3Homogeneous

@[expose] public section


/-!
# Quantitative finite covers of projective directions

A bound is witnessed by a finite list of vector lines. It can be
checked by ruling out a tuple of one more pairwise distinct rays.
At most ten distinct projective points impose independent conditions
on degree-nine forms, by products of separating linear equations.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

variable {A B : V → Prop}

/-- A cover by at most n projective points. -/
def Bound (A : V → Prop) (n : ℕ) : Prop :=
  ∃ s : Finset (Submodule ℂ V), s.card ≤ n ∧ ∀ v, v ≠ 0 → A v → ray v ∈ s

structure Distinct (p : Fin n → V) : Prop where
  nz : ∀ i, p i ≠ 0
  inj : Function.Injective (fun i => ray (p i))

lemma Distinct.indep {p : Fin n → V} (H : Distinct p) {i j : Fin n} (he : i ≠ j) :
    LinearIndependent ℂ ![p i,p j] :=
  li_of_ne_ray (H.nz i) (H.nz j) (fun h => he (H.inj h))

lemma path_distinct (p : QBranch.Path h n) (hn : ¬ ∀ L, IsFF1DOpenQ h L) : Distinct p.v :=
  ⟨p.nz,fun i j he => Classical.byContradiction fun hn' =>
    ne_ray_of_li (p.pair_independent hn i j hn') he⟩

namespace Bound

lemma few (H : Bound A n) : Few A := by
  obtain ⟨s,_,he⟩ := H
  exact ⟨s,s.finite_toSet,he⟩

lemma mono (H : Bound A n) (he : ∀ v, v ≠ 0 → B v → A v) : Bound B n := by
  obtain ⟨s,hs,hf⟩ := H
  exact ⟨s,hs,fun v hv hh => hf v hv (he v hv hh)⟩

lemma weaken (H : Bound A n) (he : n ≤ m) : Bound A m := by
  obtain ⟨s,hs,hf⟩ := H
  exact ⟨s,hs.trans he,hf⟩

lemma union (H : Bound A n) (K : Bound B m) : Bound (fun v => A v ∨ B v) (n+m) := by
  classical
  obtain ⟨s,hs,hf⟩ := H
  obtain ⟨t,ht,hg⟩ := K
  exact ⟨s ∪ t,(Finset.card_union_le _ _).trans (Nat.add_le_add hs ht),
    fun v hv h => Finset.mem_union.mpr (h.imp (hf v hv) (hg v hv))⟩

lemma none (he : ∀ v, v ≠ 0 → ¬ A v) : Bound A 0 :=
  ⟨∅,le_rfl,fun v hv hh => (he v hv hh).elim⟩

lemma point (x : V) : Bound (fun v => ray v = ray x) 1 :=
  ⟨{ray x},by simp,fun _ _ he => Finset.mem_singleton.mpr he⟩

lemma single (he : ∀ u v, u ≠ 0 → v ≠ 0 → A u → A v → ray u = ray v) : Bound A 1 := by
  by_cases ha : ∃ v, v ≠ 0 ∧ A v
  · obtain ⟨v,hv,hh⟩ := ha
    exact (point v).mono fun u hu h => he u v hu hv h hh
  exact (none fun v hv h => ha ⟨v,hv,h⟩).weaken (by decide)

lemma intersection (hi : LinearIndependent ℂ ![z,w]) :
    Bound (fun x => ev z x = 0 ∧ ev w x = 0) 1 := by
  apply (point (normal z w)).mono
  exact fun _ hx h => normal_unique hi hx ((ev_comm _ _).trans h.1) ((ev_comm _ _).trans h.2)

lemma count {ι : Type} (H : Bound A n) (T : Finset ι) (p : ι → V)
    (hi : Set.InjOn (fun i => ray (p i)) T) (hp : ∀ i ∈ T, p i ≠ 0)
    (ha : ∀ i ∈ T, A (p i)) : T.card ≤ n := by
  classical
  obtain ⟨s,hs,hf⟩ := H
  have he : T.image (fun i => ray (p i)) ⊆ s := by
    intro L hL
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hL
    exact hf _ (hp _ hi) (ha _ hi)
  have hh := (Finset.card_le_card he).trans hs
  rwa [Finset.card_image_of_injOn hi] at hh

lemma length (H : Bound A n) {p : Fin m → V} (hi : Distinct p)
    (hp : ∀ i, A (p i)) : m ≤ n := by
  simpa using H.count Finset.univ p hi.inj.injOn (fun i _ => hi.nz i) (fun i _ => hp i)

lemma more (hn : ¬ Bound A n) : ∃ p : Fin (n+1) → V, Distinct p ∧ ∀ i, A (p i) := by
  classical
  induction n with
  | zero =>
    obtain ⟨v,hv,he⟩ : ∃ v, v ≠ 0 ∧ A v := by
      by_contra! hh
      exact hn (none hh)
    exact ⟨fun _ => v,⟨fun _ => hv,fun i j _ => by omega⟩,fun _ => he⟩
  | succ n ih =>
    obtain ⟨p,hp,ha⟩ := ih (fun h => hn (h.weaken (Nat.le_succ _)))
    let s := Finset.univ.image (fun i => ray (p i))
    obtain ⟨v,hv,hb,hv'⟩ : ∃ v, v ≠ 0 ∧ A v ∧ ray v ∉ s := by
      by_contra! he
      exact hn ⟨s,Finset.card_image_le.trans (by simp),he⟩
    let q : Fin (n+2) → V := Fin.cons v p
    have h₁ (i : Fin (n+2)) : q i ≠ 0 ∧ A (q i) := by
      refine Fin.cases ?_ ?_ i
      · exact ⟨hv,hb⟩
      · intro j
        simp only [q,Fin.cons_succ]
        exact ⟨hp.nz j,ha j⟩
    have h₂ (i : Fin (n+1)) : ray v ≠ ray (p i) :=
      fun he => hv' (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he.symm⟩)
    refine ⟨q,⟨fun i => (h₁ i).1,?_⟩,fun i => (h₁ i).2⟩
    intro i
    refine Fin.cases ?_ ?_ i
    · intro j
      refine Fin.cases ?_ ?_ j
      · exact fun _ => rfl
      · intro k
        simp only [q,Fin.cons_zero,Fin.cons_succ]
        exact fun he => (h₂ k he).elim
    · intro k j
      refine Fin.cases ?_ ?_ j
      · simp only [q,Fin.cons_zero,Fin.cons_succ]
        exact fun he => (h₂ k he.symm).elim
      · intro l
        simp only [q,Fin.cons_succ]
        exact fun he => congrArg Fin.succ (hp.inj he)

theorem of_test (ht : ∀ p : Fin (n+1) → V, Distinct p → (∀ i, A (p i)) → False) : Bound A n := by
  by_contra hn
  obtain ⟨p,hp,ha⟩ := more hn
  exact ht p hp ha


theorem transfer (H : Bound A n) (R : V → V → Prop)
    (hcov : ∀ y, y ≠ 0 → B y → ∃ x, x ≠ 0 ∧ A x ∧ R x y)
    (hu : ∀ x x' y y', x ≠ 0 → x' ≠ 0 → y ≠ 0 → y' ≠ 0 →
      A x → A x' → R x y → R x' y' → ray x = ray x' → ray y = ray y') : Bound B n := by
  apply of_test
  intro p hp ha
  choose q hq hA hr using fun i => hcov _ (hp.nz i) (ha i)
  have hh : Distinct q :=
    ⟨hq,fun i j he => hp.inj (hu _ _ _ _ (hq i) (hq j) (hp.nz i) (hp.nz j)
      (hA i) (hA j) (hr i) (hr j) he)⟩
  exact (Nat.not_succ_le_self _) (H.length hh hA)

lemma from_targets (hp : NoPred h) (H : Bound A n) :
    Bound (fun u => ∃ v, v ≠ 0 ∧ A v ∧ tensorVecQ u v ∈ opKerQ h) n := by
  apply H.transfer (fun v u => tensorVecQ u v ∈ opKerQ h) (fun _ _ hv => hv)
  intro v v' u u' hv _ hu hu' _ _ he he' hr
  exact ray_pred hp hu hv hu' he (ray_edge he' rfl hr.symm)

lemma from_sources (hs : NoSucc h) (H : Bound A n) :
    Bound (fun u => ∃ v, v ≠ 0 ∧ A v ∧ tensorVecQ v u ∈ opKerQ h) n := by
  apply (H.from_targets ((noPred_rev h).mpr hs)).mono
  rintro _ _ ⟨v,hv,ha,he⟩
  exact ⟨v,hv,ha,(edge_rev _ _ _).mpr he⟩

end Bound

namespace Forms
open MvPolynomial

def evaluate (n : ℕ) (p : Fin m → V) : Space n →ₗ[ℂ] Qudit m where
  toFun f i := eval (p i) f.val
  map_add' f g := by ext i; simp
  map_smul' r f := by
    funext i
    change eval (p i) (r • f.val) = r * eval (p i) f.val
    rw [smul_eq_C_mul,map_mul,eval_C]

lemma evaluate_apply (p : Fin m → V) (q : Space n) (i : Fin m) :
    evaluate n p q i = eval (p i) q.val := rfl

lemma separating_forms {p : Fin m → V} (hp : Distinct p) (i : Fin m) :
    ∃ z : Fin m → V, (∀ j, ev (z j) (p i) = 1) ∧ (∀ j, i ≠ j → ev (z j) (p j) = 0) := by
  have he (j : Fin m) : ∃ z, ev z (p i) = 1 ∧ (i ≠ j → ev z (p j) = 0) := by
    by_cases hh : i = j
    · obtain ⟨z,hz⟩ := ev_surjective (hp.nz i) 1
      exact ⟨z,(ev_comm _ _).trans hz,fun h => (h hh).elim⟩
    obtain ⟨z,hz,hy⟩ := dual_left (hp.indep hh)
    exact ⟨z,hz,fun _ => hy⟩
  choose z hz he' using he
  exact ⟨z,hz,he'⟩

theorem separate {p : Fin m → V} (hp : Distinct p) (hn : m ≤ n+1) (i : Fin m) :
    ∃ f : Space n, evaluate n p f = Pi.single i 1 := by
  obtain ⟨z,hz,ht⟩ := separating_forms hp i
  let T := Finset.univ.erase i
  have hT : T.card = m-1 := by simp [T]
  have hr : (∏ j ∈ T, lin (z j)).IsHomogeneous (m-1) := by
    simpa only [Finset.sum_const,smul_eq_mul,mul_one,Nat.cast_id,hT] using
      IsHomogeneous.prod T (fun j => lin (z j)) (fun _ => 1) (fun _ _ => lin_degree _)
  have he := hr.mul ((lin_degree (z i)).pow (n-(m-1)))
  rw [one_mul,Nat.add_sub_of_le (by omega : m-1 ≤ n)] at he
  refine ⟨⟨_,he⟩,?_⟩
  funext j
  rw [evaluate_apply]
  simp only [map_mul,map_pow,map_prod,eval_lin,Pi.single_apply]
  by_cases hj : j = i
  · subst j
    simp [hz]
  · rw [ite_eq_right hj]
    have hmem : j ∈ T := Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩
    rw [Finset.prod_eq_zero hmem (ht j (Ne.symm hj)),zero_mul]

theorem evaluate_onto {p : Fin m → V} (hp : Distinct p) (hn : m ≤ n+1) :
    Function.Surjective (evaluate n p) := by
  intro v
  choose f hf using fun i => separate hp hn i
  refine ⟨∑ i, v i • f i,?_⟩
  rw [map_sum]
  funext j
  simp [map_smul,hf,Finset.sum_apply,Pi.single_apply]

end Forms
end
end QR3
end PU2
