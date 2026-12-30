module

public import PU2.QutritRank3TheoremM

@[expose] public section


/-!
# Last-slice quotients, a jump and its incoming path

After a vanishing first restriction the difference of successive
dimensions is the dimension of W, the quotient by the next cut.
The maps to the preceding W are the last-site slices and jointly
detect nonzero elements. At an interior one-dimensional W, every
nonzero incoming row has the entire next column space as successors.

A jump from one to at least two is therefore a genuine branch. With
unique predecessors, the rows leading into it have a common direction.
All previous steps of that particular word can be recovered backwards,
even at levels where the quotient is larger than one. A second jump
would make the resulting path revisit the first branch.
-/

namespace PU2
namespace QR3
open QBranch QBoundary QFront QWord EdgeRank
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

def diff (h : TwoQuditOp 3) (n : ℕ) := hilb h n - hilb h (n+1)

def Jump (h : TwoQuditOp 3) (n : ℕ) : Prop := diff h n = 1 ∧ 2 ≤ diff h (n+1)

lemma diff_reverse (h : TwoQuditOp 3) (n : ℕ) : diff (revOp h) n = diff h n := by
  rw [diff,diff,hilb_reverse,hilb_reverse]

lemma diff_eq (hn : 2 ≤ n) (hz : D h n z = ⊥) : diff h n = Module.finrank ℂ (W h n z) := by
  have he : Module.finrank ℂ (W h n z) + hilb h (n+1) = hilb h n :=
    W_difference (D_vanish_step h hn hz)
  rw [diff,← he,Nat.add_sub_cancel]

lemma diff_add (hm : 2 ≤ m) (hd : dim h m = 0) (hn : m ≤ n) :
    diff h n + hilb h (n+1) = hilb h n := by
  obtain ⟨z,hz⟩ := (dim_zero_iff _ _).mp hd
  have he := D_vanish_of_le h hm hn hz
  rw [diff_eq (hm.trans hn) he]
  exact W_difference (D_vanish_step h (hm.trans hn) he)

lemma diff_positive (F : FinCase h) (hm : 2 ≤ m) (hd : dim h m = 0)
    (hn : m ≤ n) (hf : IsFF1DOpenQ h n) : 0 < diff h n :=
  Nat.sub_pos_of_lt (strict_drop h (hm.trans hn) (dim_zero_of_le h hm hn hd) F.finite hf)

lemma functional_ne {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {e : E} (he : e ≠ 0) : ∃ f : Module.Dual ℂ E, f e ≠ 0 := by
  let b := Module.finBasis ℂ E
  have hn : b.repr e ≠ 0 := fun he' => he (b.repr.map_eq_zero_iff.mp he')
  obtain ⟨i,hi⟩ : ∃ i, b.repr e i ≠ 0 := by
    by_contra! h0
    exact hn (Finsupp.ext h0)
  exact ⟨b.coord i,hi⟩

lemma step_some (hn : 1 ≤ n) (hz : D h n z = ⊥) {u : W h (n+1) z} (hu : u ≠ 0) :
    ∃ i, step h n z i u ≠ 0 := by
  by_contra! he
  exact hu (steps_detect hn hz u he)

lemma expose_some (hn : 1 ≤ n) (hz : D h n z = ⊥) {u : W h (n+1) z} (hu : u ≠ 0) :
    ∃ f, expose h n z f u ≠ 0 := by
  obtain ⟨i,hi⟩ := step_some hn hz hu
  obtain ⟨f,hf⟩ := functional_ne hi
  exact ⟨f,fun he => hf (congrFun he i)⟩

/-- The shorter quotient may have arbitrary dimension. -/
lemma one_pair (g : W h (n+1) z ≃ₗ[ℂ] ℂ) (f : Module.Dual ℂ (W h n z))
    (u : W h (n+1) z) (v : W h (n+2) z) :
    tensorVecQ (expose h n z f u) (expose h (n+1) z g.toLinearMap v) ∈ opKerQ h := by
  have he : tensorVecQ (expose h n z f u) (expose h (n+1) z g.toLinearMap v) =
      g u • (fun p : Fin 3 × Fin 3 => f (step h n z p.1 (step h (n+1) z p.2 v))) := by
    funext p
    have hv (w : W h (n+1) z) : g w • u = g u • w := by
      apply g.injective
      rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
    change f (step h n z p.1 u) * g (step h (n+1) z p.2 v) =
      g u • f (step h n z p.1 (step h (n+1) z p.2 v))
    rw [mul_comm,← smul_eq_mul,← map_smul,← map_smul,hv,map_smul,map_smul]
  rw [he]
  exact Submodule.smul_mem _ _ (step_pair _ _ _ _ _)

lemma one_rank (hn : 2 ≤ n) (hz : D h n z = ⊥) (hd : diff h (n+1) = 1)
    (f : Module.Dual ℂ (W h n z)) (u : W h (n+1) z) :
    diff h (n+2) ≤ Module.finrank ℂ (succ h (expose h n z f u)) := by
  have hz' := D_vanish_step h hn hz
  rw [diff_eq (by omega) hz'] at hd
  obtain ⟨g⟩ := exists_coordinate _ hd
  rw [diff_eq (by omega) (D_vanish_step h (by omega) hz'),
    ← expose_rank (by omega) hz' g]
  apply Submodule.finrank_mono
  rintro _ ⟨v,rfl⟩
  exact one_pair g f u v

lemma one_row (hn : 2 ≤ n) (hz : D h n z = ⊥) (hd : diff h (n+1) = 1) :
    ∃ u : W h (n+1) z, u ≠ 0 ∧ ∃ f, expose h n z f u ≠ 0 := by
  rw [diff_eq (by omega) (D_vanish_step h hn hz)] at hd
  obtain ⟨g⟩ := exists_coordinate _ hd
  have hu : g.symm 1 ≠ 0 := g.symm.map_ne_zero_iff.mpr one_ne_zero
  exact ⟨_,hu,expose_some (by omega) hz hu⟩

/-- All evaluations of the last transition of a single nonzero
quotient word belong to the same line. The index n is the lower
degree of that transition. -/
def TailAt (h : TwoQuditOp 3) (n : ℕ) (z x : V) : Prop :=
  x ≠ 0 ∧ ∃ u : W h (n+1) z, u ≠ 0 ∧ ∀ f, expose h n z f u ∈ ray x

lemma succ_ray_eq (h : TwoQuditOp 3) (hr : ray x = ray y) : succ h x = succ h y :=
  le_antisymm (fun _ he => ray_edge he hr rfl) (fun _ he => ray_edge he hr.symm rfl)

lemma pred_ray_eq (h : TwoQuditOp 3) (hr : ray x = ray y) : pred h x = pred h y :=
  le_antisymm (fun _ he => ray_edge he rfl hr) (fun _ he => ray_edge he rfl hr.symm)

lemma TailAt.bound (T : TailAt h n z x) (hn : 2 ≤ n) (hz : D h n z = ⊥)
    (hd : diff h (n+1) = 1) : diff h (n+2) ≤ Module.finrank ℂ (succ h x) := by
  obtain ⟨_,u,hu,hh⟩ := T
  obtain ⟨f,hf⟩ := expose_some (by omega) hz hu
  rw [← succ_ray_eq h (ray_of_mem hf (hh f))]
  exact one_rank hn hz hd f u

lemma TailAt.column (_T : TailAt h (n+1) z x) {u : W h (n+2) z}
    (hh : ∀ f, expose h (n+1) z f u ∈ ray x) (i : Fin 3)
    (g : Module.Dual ℂ (W h n z)) :
    expose h n z g (step h (n+1) z i u) ∈ pred h x := by
  let M : Pair := fun p => g (step h n z p.1 (step h (n+1) z p.2 u))
  have hr (k : Fin 3) : rowAt k M ∈ ray x := hh (g.comp (step h n z k))
  obtain ⟨v,hv⟩ := row_direction hr
  have he : tensorVecQ v x ∈ opKerQ h := hv ▸ (show M ∈ opKerQ h from step_pair _ _ _ _ _)
  have hc : expose h n z g (step h (n+1) z i u) = x i • v := by
    funext k
    exact (congrFun hv (k,i)).trans (mul_comm _ _)
  rw [hc]
  exact (pred h x).smul_mem _ he


lemma TailAt.previous (T : TailAt h (n+1) z x) (hp : NoPred h) (hn : 2 ≤ n)
    (hz : D h n z = ⊥) : ∃ y, TailAt h n z y ∧ tensorVecQ x y ∈ opKerQ (revOp h) := by
  obtain ⟨hx,u,hu,hh⟩ := T
  obtain ⟨i,hi⟩ := step_some (by omega) (D_vanish_step h hn hz) hu
  obtain ⟨f,hf⟩ := expose_some (by omega) hz hi
  have he := TailAt.column (show TailAt h (n+1) z x from ⟨hx,u,hu,hh⟩) hh i f
  have hl := line_rank (hp x hx) hf he
  refine ⟨_,⟨hf,_,hi,fun g => ?_⟩,?_⟩
  · rw [ray,← hl]
    exact TailAt.column ⟨hx,u,hu,hh⟩ hh i g
  · rwa [← mem_succ,succ_rev]

/-- Follow a fixed nonzero transition all the way back. In particular
the earlier endpoint is still an exposed direction, so a previous
jump there would yield a second branching vertex. -/
theorem TailAt.path (T : TailAt h n z x) (hp : NoPred h) (hm : 2 ≤ m)
    (hz : D h m z = ⊥) (hle : m ≤ n) :
    ∃ p : QBranch.Path (revOp h) (n-m+1), p.v 0 = x ∧ TailAt h m z (p.v (Fin.last (n-m))) := by
  induction n, hle using Nat.le_induction generalizing x with
  | base =>
    rw [Nat.sub_self]
    obtain ⟨p,rfl⟩ := starts_zero (h := revOp h) T.1
    exact ⟨p,rfl,T⟩
  | succ n hn ih =>
    obtain ⟨y,Ty,he⟩ := T.previous hp (hm.trans hn) (D_vanish_of_le h hm hn hz)
    obtain ⟨p,hp₀,ht⟩ := ih Ty
    rw [show n+1-m = n-m+1 by omega]
    rw [← hp₀] at he
    refine ⟨p.prepend T.1 he,by simp [Path.prepend],?_⟩
    change TailAt h m z (Fin.cons (α := fun _ => V) x p.v (Fin.last (n-m)).succ)
    rwa [Fin.cons_succ]

lemma Jump.rank_succ (J : Jump h (n+1)) (hn : 2 ≤ n) (hz : D h n z = ⊥) :
    ∃ x : V, x ≠ 0 ∧ diff h (n+2) ≤ Module.finrank ℂ (succ h x) := by
  obtain ⟨u,_,f,hf⟩ := one_row hn hz J.1
  exact ⟨_,hf,one_rank hn hz J.1 f u⟩

lemma Jump.rank (J : Jump h n) (hm : 2 ≤ m) (hd : dim h m = 0) (hn : m < n) :
    ∃ x : V, x ≠ 0 ∧ diff h (n+1) ≤ Module.finrank ℂ (succ h x) := by
  obtain ⟨r,rfl⟩ : ∃ r, n = r+1 := ⟨n-1,by omega⟩
  obtain ⟨z,hz⟩ := (dim_zero_iff h r).mp (dim_zero_of_le _ hm (by omega) hd)
  exact J.rank_succ (by omega) hz

theorem Jump.two (J : Jump h n) (F : FinCase h) (hm : 2 ≤ m)
    (hd : dim h m = 0) (hn : m < n) : diff h (n+1) = 2 := by
  obtain ⟨x,hx,he⟩ := J.rank hm hd hn
  exact le_antisymm (he.trans (succ_lt_top F.finite hx)) J.2

lemma no_jump (hs : NoSucc h) (hm : 2 ≤ m) (hd : dim h m = 0) (hn : m < n)
    (he : diff h n = 1) : diff h (n+1) ≤ 1 := by
  by_contra! hh
  obtain ⟨x,hx,hr⟩ := Jump.rank (show Jump h n from ⟨he,hh⟩) hm hd hn
  exact hh.not_ge (hr.trans (hs x hx))

lemma Jump.tail (J : Jump h (n+1)) (hp : NoPred h) (hn : 2 ≤ n) (hz : D h n z = ⊥) :
    ∃ x, TailAt h n z x ∧ Branches h x := by
  obtain ⟨u,hu,f,hf⟩ := one_row hn hz J.1
  have hb (g) : 2 ≤ Module.finrank ℂ (succ h (expose h n z g u)) :=
    J.2.trans (one_rank hn hz J.1 g u)
  refine ⟨_,⟨hf,u,hu,?_⟩,hb f⟩
  intro g
  exact Submodule.mem_span_singleton.mpr (only_one_successor_branch hp hf (hb f) (hb g))

/-- T1 in edge counts. The predecessor path has n-m-1 edges. -/
theorem Jump.incoming (J : Jump h n) (hp : NoPred h) (hm : 2 ≤ m)
    (hd : dim h m = 0) (hn : m < n) :
    ∃ x : V, x ≠ 0 ∧ Branches h x ∧ Starts (revOp h) (n-m-1) x := by
  obtain ⟨r,rfl⟩ : ∃ r, n = r+1 := ⟨n-1,by omega⟩
  obtain ⟨z,hz⟩ := (dim_zero_iff _ _).mp hd
  obtain ⟨x,T,hx⟩ := J.tail hp (by omega) (D_vanish_of_le h hm (by omega) hz)
  obtain ⟨p,hp',_⟩ := T.path hp hm hz (by omega)
  rw [show r+1-m-1 = r-m by omega]
  exact ⟨x,T.1,hx,p,hp'⟩

theorem Jump.unique (J : Jump h n) (F : FinCase h) (hp : NoPred h) (hm : 2 ≤ m)
    (hd : dim h m = 0) {k : ℕ} (hk : m < k) (hkn : k < n) : ¬ Jump h k := by
  intro I
  obtain ⟨r,rfl⟩ : ∃ r, n = r+1 := ⟨n-1,by omega⟩
  obtain ⟨s,rfl⟩ : ∃ s, k = s+1 := ⟨k-1,by omega⟩
  obtain ⟨z,hz⟩ := (dim_zero_iff _ _).mp hd
  have hs : 2 ≤ s := by omega
  have hz' := D_vanish_of_le h hm (by omega : m ≤ s) hz
  obtain ⟨x,T,hx⟩ := J.tail hp (by omega) (D_vanish_of_le h hm (by omega) hz)
  obtain ⟨p,h₀,ht⟩ := T.path hp hs hz' (by omega)
  have he := I.2.trans (ht.bound hs hz' I.1)
  have hh := Submodule.mem_span_singleton.mpr (only_one_successor_branch hp T.1 hx he)
  rw [← h₀] at hh
  exact p.no_repeat F.reverse.finite 0 (Fin.last _) (by change 0 < r-s; omega) hh

end
end QR3

theorem qutrit_rank_three_jump_location (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 6) (hn : ¬ ∀ L, IsFF1DOpenQ h L)
    (hp : QBranch.NoPred h) {m n : ℕ} (hm : 2 ≤ m) (hd : QBoundary.dim h m = 0)
    (hle : m < n) (hj : QR3.Jump h n) :
    QR3.diff h (n+1) = 2 ∧
    (∃ x : Qudit 3, x ≠ 0 ∧ QBranch.Branches h x ∧ QBranch.Starts (revOp h) (n-m-1) x) ∧
    ∀ k, m < k → k < n → ¬ QR3.Jump h k :=
  ⟨hj.two ⟨hk,hn⟩ hm hd hle,hj.incoming hp hm hd hle,
    fun _ hk' hkn => hj.unique ⟨hk,hn⟩ hp hm hd hk' hkn⟩

end PU2
