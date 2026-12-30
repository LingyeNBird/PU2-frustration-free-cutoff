module

public import PU2.QutritRank4PolynomialRanks

@[expose] public section


/-!
# Choosing boundary tests at actual complex points

We simultaneously attain the minimum boundary dimensions, avoid finitely
many prescribed projective directions and test first or last contraction
on the given two-site space. The rank tests work in arbitrary local
dimension. They do not assume that the operator is positive.
-/

namespace PU2
namespace QPoly
open Filter QBranch QBoundary
open scoped BigOperators Matrix

noncomputable section

variable {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- A test preserved away from finitely many parameters on curves on
which it succeeds at least once, supplied with one successful point. -/
structure Good (A : E → Prop) : Prop where
  stable : Stable A
  exists_point : ∃ x, A x

namespace Good

variable {A B : E → Prop}

lemma both (h₁ : Good A) (h₂ : Good B) : Good fun x => A x ∧ B x :=
  ⟨Stable.and h₁.stable h₂.stable,
    Stable.simultaneous h₁.stable h₂.stable h₁.exists_point h₂.exists_point⟩

lemma meet (h₁ : Good A) (h₂ : Good B) : ∃ x, A x ∧ B x :=
  (h₁.both h₂).exists_point

lemma finite {ι : Type} {S : Set ι} (hs : S.Finite) {P : ι → E → Prop}
    (hp : ∀ i ∈ S, Good (P i)) : Good fun x => ∀ i ∈ S, P i x :=
  ⟨Stable.finite_all hs (fun i hi => (hp i hi).stable),
    Stable.finite_meet hs (fun i hi => (hp i hi).stable) (fun i hi => (hp i hi).exists_point)⟩

lemma nonzero [Nontrivial E] [FiniteDimensional ℂ E] : Good fun x : E => x ≠ 0 :=
  ⟨Stable.nonzero,exists_ne 0⟩

lemma preimage (ha : Good A) (f : F →ₗ[ℂ] E) (hf : Function.Surjective f) :
    Good fun v => A (f v) := by
  obtain ⟨v,hv⟩ := ha.exists_point
  obtain ⟨u,rfl⟩ := hf v
  exact ⟨Stable.pull ha.stable (fun h => h.map f),u,hv⟩

end Good

variable {d : ℕ}

lemma curve_left (K : Submodule ℂ (TwoQudit d)) {z : ℂ → Qudit d}
    (hz : Curve z) : Family fun t => EdgeRank.left K (z t) := by
  intro M
  apply Curve.of_coord
  intro b
  exact Scalar.sum (a := fun i t => z t i * M.val (i,b))
    (fun i => (hz.coord i).mul (Scalar.const _))

lemma curve_right (K : Submodule ℂ (TwoQudit d)) {z : ℂ → Qudit d}
    (hz : Curve z) : Family fun t => EdgeRank.right K (z t) := by
  intro M
  apply Curve.of_coord
  intro a
  exact Scalar.sum (a := fun i t => M.val (a,i) * z t i)
    (fun i => (Scalar.const _).mul (hz.coord i))

lemma curve_cut (h : TwoQuditOp d) (n : ℕ) {z : ℂ → Qudit d}
    (hz : Curve z) : Family fun t => cut h n (z t) := by
  intro Φ
  apply Curve.of_subtype
  apply Curve.of_coord
  intro s
  exact Scalar.sum (a := fun i t => z t i * Φ.val (Fin.cons i s))
    (fun i => (hz.coord i).mul (Scalar.const _))

lemma curve_last {z : ℂ → Qudit d} (hz : Curve z) :
    Family fun t => lastEval (z t) := by
  intro M
  apply Curve.of_coord
  intro a
  exact Scalar.sum (a := fun i t => z t i * M (a,i))
    (fun i => (hz.coord i).mul (Scalar.const _))

lemma curve_first {z : ℂ → Qudit d} (hz : Curve z) :
    Family fun t => firstEval (z t) := by
  intro M
  apply Curve.of_coord
  intro b
  exact Scalar.sum (a := fun i t => z t i * M (i,b))
    (fun i => (hz.coord i).mul (Scalar.const _))

lemma curve_ev {z : ℂ → Qudit d} (hz : Curve z) (v : Qudit d) :
    Scalar fun t => ev (z t) v :=
  Scalar.sum (a := fun i t => z t i * v i) (fun i => (hz.coord i).mul (Scalar.const _))

theorem good_cut (h : TwoQuditOp d) (n : ℕ) :
    Good fun z => Module.finrank ℂ (D h n z) = dim h n := by
  refine ⟨?_,exists_dim_eq h n⟩
  intro x hx u hu
  cases n with
  | zero => exact Eventually.of_forall (fun _ => hu)
  | succ m =>
    filter_upwards [(curve_cut h m hx).generic_nullity u] with t ht
    exact le_antisymm (ht.trans_eq hu) (dim_le h _ _)

lemma stable_cut_le (h : TwoQuditOp d) (n k : ℕ) :
    Stable fun z => Module.finrank ℂ (D h n z) ≤ k := by
  cases n with
  | zero => exact fun _ _ _ he => Eventually.of_forall (fun _ => he)
  | succ m => exact Stable.nullity (L := cut h m) (curve_cut h m) k

lemma good_pair (h : TwoQuditOp 3) (hk : 5 ≤ Module.finrank ℂ (opKerQ h))
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    Good fun z => Function.Surjective (EdgeRank.left (opKerQ h) z) :=
  ⟨Stable.surj (L := EdgeRank.left (opKerQ h)) (curve_left _),five_pencil h hk hn⟩

def onLast (K : Submodule ℂ (TwoQudit d)) (z : Qudit d) : K →ₗ[ℂ] Qudit d :=
  (lastEval z).comp K.subtype

lemma onLast_apply (K : Submodule ℂ (TwoQudit d)) (z : Qudit d) (M : K) :
    onLast K z M = lastEval z M.val := rfl

lemma good_last (h : TwoQuditOp 3) (hk : 5 ≤ Module.finrank ℂ (opKerQ h))
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    Good fun z => Function.Surjective (onLast (opKerQ h) z) := by
  refine ⟨Stable.surj (L := onLast _) (fun hx => (curve_last hx).pre _),?_⟩
  have hr : 5 ≤ Module.finrank ℂ (opKerQ (revOp h)) := by
    rw [finrank_opKerQ_revOp_b4]
    exact hk
  obtain ⟨z,hz⟩ := (good_pair (revOp h) hr (not_all_rev hn)).exists_point
  refine ⟨z,fun v => ?_⟩
  obtain ⟨M,rfl⟩ := hz v
  exact ⟨⟨fun p => M.val (p.2,p.1),(mem_opKerQ_revOp_iff h _).mp M.2⟩,rfl⟩

lemma onLast_full {K : Submodule ℂ (TwoQudit d)} {z : Qudit d}
    (hz : Function.Surjective (onLast K z)) : K.map (lastEval z) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  obtain ⟨M,rfl⟩ := hz v
  exact ⟨_,M.2,rfl⟩

lemma onLast_dim {h : TwoQuditOp 3} {z : V} (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hz : Function.Surjective (onLast (opKerQ h) z)) :
    Module.finrank ℂ ↥(opKerQ h ⊓ LinearMap.ker (lastEval z)) = 2 := by
  have hr := Path.projection_rank (opKerQ h) (lastEval z)
  rw [hk,onLast_full hz,finrank_top,Module.finrank_fin_fun] at hr
  exact (show ∀ m : ℕ, 3+m = 5 → m = 2 by omega) _ hr

lemma stable_no_pred (h : TwoQuditOp 3) : Stable fun v => ¬ HasPred h v := by
  let A := fun v => h.mulVecLin.comp (makeLeft v)
  have he (v : V) : ¬ HasPred h v ↔ Function.Injective (A v) := by
    rw [injective_iff_map_eq_zero]
    exact ⟨fun hn u he => Classical.byContradiction (fun hu => hn ⟨u,hu,he⟩),
      fun hin ⟨u,hu,he⟩ => hu (hin u he)⟩
  simp_rw [he]
  apply Stable.inj (L := A)
  intro x hx u
  exact (hx.map (makeRight u)).map h.mulVecLin

lemma stable_no_succ (h : TwoQuditOp 3) : Stable fun u => ¬ HasSucc h u := by
  simp_rw [← hasPred_rev]
  exact stable_no_pred _

lemma good_nonvanish {v : Qudit d} (hv : v ≠ 0) : Good fun z => ev z v ≠ 0 := by
  refine ⟨fun _ h _ he => (curve_ev h v).generic_ne he,?_⟩
  obtain ⟨z,hz⟩ := ev_surjective hv 1
  refine ⟨z,?_⟩
  change z ⬝ᵥ v ≠ 0
  rw [dotProduct_comm]
  exact (show ev v z ≠ 0 by rw [hz]; exact one_ne_zero)

def Avoid (A : V → Prop) (z : V) : Prop := ∀ v, v ≠ 0 → A v → ev z v ≠ 0

lemma finite_reps {A : V → Prop} (ha : Few A) :
    ∃ s : Set V, s.Finite ∧ (∀ v ∈ s, v ≠ 0 ∧ A v) ∧
      ∀ v, v ≠ 0 → A v → ∃ w ∈ s, ray v = ray w := by
  classical
  obtain ⟨S,hS,hm⟩ := ha
  let T := {L | ∃ v, v ≠ 0 ∧ A v ∧ ray v = L}
  have ht : T.Finite := hS.subset (by rintro _ ⟨v,hv,h',rfl⟩; exact hm v hv h')
  have he (L : T) : ∃ v, v ≠ 0 ∧ A v ∧ ray v = L.val := L.property
  choose f hf using he
  have : Finite ↥T := ht.to_subtype
  refine ⟨Set.range f,Set.finite_range _,?_,?_⟩
  · rintro _ ⟨L,rfl⟩
    exact ⟨(hf L).1,(hf L).2.1⟩
  · intro v hv h'
    let L : T := ⟨ray v,v,hv,h',rfl⟩
    exact ⟨f L,Set.mem_range_self L,(hf L).2.2.symm⟩

theorem good_avoid {A : V → Prop} (ha : Few A) : Good (Avoid A) := by
  obtain ⟨s,hs,hm,he⟩ := finite_reps ha
  have heq : Avoid A = fun z => ∀ v ∈ s, ev z v ≠ 0 := by
    funext z
    apply propext
    refine ⟨fun h v hv => h v (hm v hv).1 (hm v hv).2,?_⟩
    intro hh v hv h' hz
    obtain ⟨w,hw,hr⟩ := he v hv h'
    obtain ⟨c,rfl⟩ := scalar_of_ray hr
    exact hh _ hw (by rw [map_smul,hz,smul_zero])
  rw [heq]
  exact Good.finite (P := fun v z => ev z v ≠ 0) hs (fun v hv => good_nonvanish (hm v hv).1)

lemma good_avoid_on {A : V → Prop} (ha : Few A) {S : Submodule ℂ V}
    (hx : ∀ v, v ≠ 0 → A v → ∃ z ∈ S, ev z v ≠ 0) :
    ∃ z ∈ S, Avoid A z := by
  obtain ⟨s,hs,hm,he⟩ := finite_reps ha
  have hg (v : V) (hv : v ∈ s) : Good fun z : S => ev z.val v ≠ 0 := by
    obtain ⟨z,hz,hne⟩ := hx v (hm v hv).1 (hm v hv).2
    exact ⟨fun _ h _ h' => (curve_ev (h.map S.subtype) v).generic_ne h',
      ⟨z,hz⟩,hne⟩
  obtain ⟨z,hz⟩ := (Good.finite (P := fun v (z : S) => ev z.val v ≠ 0) hs hg).exists_point
  refine ⟨z.val,z.property,?_⟩
  intro v hv hv' h0
  obtain ⟨w,hw,hr⟩ := he v hv hv'
  obtain ⟨c,rfl⟩ := scalar_of_ray hr
  exact hz _ hw (by rw [map_smul,h0,smul_zero])

lemma good_branch_last {h : TwoQuditOp 3} (P : Fork h) :
    Good fun z => Function.Surjective (onLast (opKerQ h) z) ∧
      ∃ y ∈ P.Y.space, ev z y ≠ 0 := by
  apply (good_last h P.hk.ge P.hn).both
  constructor
  · intro z hz t ht
    obtain ⟨y,hy,h'⟩ := ht
    exact ((curve_ev hz y).generic_ne h').mono (fun _ he => ⟨y,hy,he⟩)
  · obtain ⟨y,hy,hyn⟩ := P.Y.exists_point
    obtain ⟨z,hz⟩ := (good_nonvanish hyn).exists_point
    exact ⟨z,y,hy,hz⟩

lemma generic_cut_le (h : TwoQuditOp d) (n k : ℕ)
    (hk : dim h n ≤ k) : Good fun z => Module.finrank ℂ (D h n z) ≤ k := by
  obtain ⟨z,hz⟩ := exists_dim_eq h n
  exact ⟨stable_cut_le _ _ _,z,hz.le.trans hk⟩

lemma generic_avoid_and_cut {A : V → Prop} (ha : Few A) (h : TwoQuditOp 3)
    (n : ℕ) : ∃ z : V, z ≠ 0 ∧ Avoid A z ∧ Module.finrank ℂ (D h n z) = dim h n :=
  (Good.nonzero.both ((good_avoid ha).both (good_cut h n))).exists_point

lemma simultaneous_minima (h : TwoQuditOp d) (s : Finset ℕ) :
    ∃ z, ∀ n ∈ s, Module.finrank ℂ (D h n z) = dim h n :=
  (Good.finite (P := fun n z => Module.finrank ℂ (D h n z) = dim h n)
    s.finite_toSet (fun n _ => good_cut h n)).exists_point

lemma good_pred_gap {h : TwoQuditOp 3} (P : Fork h) :
    Good fun M : opKerQ h => ¬ HasPred h (lastEval P.ell M.val) := by
  obtain ⟨v,⟨M,hm,rfl⟩,_,hv⟩ := P.image_has_gap
  exact ⟨Stable.pull (stable_no_pred h)
    (fun hx => (hx.map (opKerQ h).subtype).map (lastEval P.ell)),⟨M,hm⟩,hv⟩

lemma good_firstOf (h : TwoQuditOp d) (n : ℕ) (S : Submodule ℂ (Qudit d))
    (k : ℕ) (he : ∃ z ∈ S, Module.finrank ℂ (D h n z) ≤ k) :
    Good fun z : S => Module.finrank ℂ (D h n z.val) ≤ k := by
  obtain ⟨z,hz,ht⟩ := he
  exact ⟨Stable.pull (stable_cut_le h n k) (fun hx => hx.map S.subtype),⟨z,hz⟩,ht⟩

lemma good_last_and_cut (h : TwoQuditOp 3) (hk : 5 ≤ Module.finrank ℂ (opKerQ h))
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (n : ℕ) :
    ∃ z, Function.Surjective (onLast (opKerQ h) z) ∧
      Module.finrank ℂ (D (revOp h) n z) = dim (revOp h) n :=
  (good_last h hk hn).meet (good_cut (revOp h) n)

lemma good_pair_and_cut (h : TwoQuditOp 3) (hk : 5 ≤ Module.finrank ℂ (opKerQ h))
    (hn : ¬ ∀ L, IsFF1DOpenQ h L) (n : ℕ) :
    ∃ z, Function.Surjective (EdgeRank.left (opKerQ h) z) ∧
      Module.finrank ℂ (D h n z) = dim h n :=
  (good_pair h hk hn).meet (good_cut h n)


lemma avoid_of_le {A B : V → Prop} {z : V} (hz : Avoid B z)
    (h : ∀ v, v ≠ 0 → A v → B v) : Avoid A z :=
  fun v hv he => hz v hv (h v hv he)

lemma good_avoid_pair {A : V → Prop} (ha : Few A) (h : TwoQuditOp 3)
    (hk : 5 ≤ Module.finrank ℂ (opKerQ h)) (hn : ¬ ∀ L, IsFF1DOpenQ h L) :
    ∃ z, Avoid A z ∧ Function.Surjective (EdgeRank.left (opKerQ h) z) :=
  (good_avoid ha).meet (good_pair h hk hn)

lemma good_avoid_fork {A : V → Prop} (ha : Few A) {h : TwoQuditOp 3} (P : Fork h) :
    ∃ z, Avoid A z ∧ Function.Surjective (onLast (opKerQ h) z) ∧
      ∃ y ∈ P.Y.space, ev z y ≠ 0 :=
  (good_avoid ha).meet (good_branch_last P)

lemma universal_dim_bound (h : TwoQuditOp d) (n k : ℕ)
    (h₀ : dim h n ≤ k) {A : Qudit d → Prop} (ha : Good A) :
    ∃ z, A z ∧ Module.finrank ℂ (D h n z) ≤ k :=
  ha.meet (generic_cut_le h n k h₀)

lemma positive_reverse {h : TwoQuditOp 3} (P : Fork h) (hd : DescentProfile h)
    (z : V) : 0 < Module.finrank ℂ (D (revOp h) 5 z) :=
  lt_of_lt_of_le (profile_reverse_positive P.hp hd) (dim_le _ _ _)

end
end QPoly
end PU2
