module

public import PU2.QutritRank4MutualBranches

@[expose] public section


/-!
# Two first-site contractions

The cut by z has image starting in the image of the pair contraction.
On the kernel of the cut by z+w, the two cuts are negatives, so each
image starts in the intersection of the two pair images. If the joint
kernel in length three vanishes, it does so at all greater lengths.
-/

namespace PU2
namespace QFront
open QBranch QBoundary
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {z w a b : V} {n : ℕ}

def image (h : TwoQuditOp 3) (z : V) := (opKerQ h).map (firstEval z)

lemma restrict_mono {S T : Submodule ℂ V} (hle : S ≤ T) (n : ℕ) :
    restrictFirst h n S ≤ restrictFirst h n T := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact fun _ he => mem_first.mpr fun t => hle (mem_first.mp he t)

lemma restrict_inf (h : TwoQuditOp 3) (S T : Submodule ℂ V) (n : ℕ) :
    restrictFirst h n (S ⊓ T) = restrictFirst h n S ⊓ restrictFirst h n T := by
  cases n with
  | zero => exact (inf_idem _).symm
  | succ n =>
    apply le_antisymm (le_inf (restrict_mono inf_le_left _) (restrict_mono inf_le_right _))
    exact fun _ he => mem_first.mpr fun t => ⟨mem_first.mp he.1 t,mem_first.mp he.2 t⟩

lemma restrict_bot (h : TwoQuditOp 3) (n : ℕ) :
    restrictFirst h (n+1) ⊥ = ⊥ := by
  apply le_antisymm _ bot_le
  intro Φ hm
  have hh (t : Fin n → Fin 3) : letter Φ.val t = 0 := mem_first.mp hm t
  change Φ = 0
  apply Subtype.ext
  funext s
  have he := congrFun (hh (Fin.tail s)) (s 0)
  change Φ.val (Fin.cons (s 0) (Fin.tail s)) = 0 at he
  rwa [Fin.cons_self_tail] at he

lemma restrict_dim_two (h : TwoQuditOp 3) (z : V) :
    Module.finrank ℂ (restrictFirst h 2 (LinearMap.ker (ev z))) =
      Module.finrank ℂ (inLeft h z) := by
  rw [restrict_plane,left_dim]

lemma cut_letter (Φ : GroundSpace1DOpenQ h (n+2)) (z : V) (t : Fin n → Fin 3) :
    letter (cut h (n+1) z Φ).val t = firstEval z (firstPair Φ.val t) := rfl

lemma cut_image_mem (Φ : GroundSpace1DOpenQ h (n+2)) (z : V) :
    cut h (n+1) z Φ ∈ restrictFirst h (n+1) (image h z) :=
  mem_first.mpr (fun t => ⟨_,firstPair_mem Φ.property t,(cut_letter Φ z t).symm⟩)

lemma range_cut_image (h : TwoQuditOp 3) (n : ℕ) (z : V) :
    LinearMap.range (cut h (n+1) z) ≤ restrictFirst h (n+1) (image h z) := by
  rintro _ ⟨Φ,rfl⟩
  exact cut_image_mem _ _

lemma cut_growth (h : TwoQuditOp 3) (n : ℕ) (z : V) :
    Module.finrank ℂ (GroundSpace1DOpenQ h (n+2)) ≤
      Module.finrank ℂ (restrictFirst h (n+1) (image h z)) +
        Module.finrank ℂ (D h (n+2) z) := by
  rw [← cut_rank_nullity h (n+1) z]
  exact Nat.add_le_add_right (Submodule.finrank_mono (range_cut_image _ _ _)) _

lemma cut_add (Φ : GroundSpace1DOpenQ h (n+1)) (z w : V) :
    cut h n (z+w) Φ = cut h n z Φ + cut h n w Φ := by
  apply Subtype.ext
  ext t
  simp [cut_apply,add_mul,Finset.sum_add_distrib]

lemma image_inf {Φ : GroundSpace1DOpenQ h (n+2)}
    (hm : Φ ∈ D h (n+2) (z+w)) :
    cut h (n+1) z Φ ∈ restrictFirst h (n+1) (image h z ⊓ image h w) := by
  have he := LinearMap.mem_ker.mp (show Φ ∈ LinearMap.ker (cut h (n+1) (z+w)) from hm)
  rw [cut_add] at he
  rw [restrict_inf]
  exact ⟨cut_image_mem _ _,(eq_neg_of_add_eq_zero_left he).symm ▸
    (restrictFirst h _ (image h w)).neg_mem (cut_image_mem Φ w)⟩

def joint (h : TwoQuditOp 3) (n : ℕ) (z w : V) := D h n z ⊓ D h n w

lemma joint_step (hz : joint h (n+1) z w = ⊥) : joint h (n+2) z w = ⊥ := by
  apply le_antisymm _ bot_le
  intro Φ hm
  have he (a : Fin 3) : dropLast h (n+1) a Φ ∈ joint h (n+1) z w :=
    ⟨(D_slices _ _ _ _).mp hm.1 a,(D_slices _ _ _ _).mp hm.2 a⟩
  change Φ = 0
  apply eq_of_drop_eq
  intro a
  rw [map_zero]
  exact (show dropLast h (n+1) a Φ ∈ (⊥ : Submodule ℂ (GroundSpace1DOpenQ h (n+1)))
    from hz ▸ he a)

lemma joint_later {m : ℕ} (hm : 1 ≤ m) (hle : m ≤ n)
    (he : joint h m z w = ⊥) : joint h n z w = ⊥ := by
  induction n, hle using Nat.le_induction with
  | base => exact he
  | succ n hmn ih =>
    obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
    exact joint_step ih

lemma sum_zero (hz : joint h (n+2) z w = ⊥)
    (hi : restrictFirst h (n+1) (image h z ⊓ image h w) = ⊥) :
    D h (n+2) (z+w) = ⊥ := by
  apply le_antisymm _ bot_le
  intro Φ hm
  have h₁ := image_inf hm
  rw [hi,Submodule.mem_bot] at h₁
  have h₂ := LinearMap.mem_ker.mp (show Φ ∈ LinearMap.ker (cut h (n+1) (z+w)) from hm)
  rw [cut_add,h₁,zero_add] at h₂
  have hh : Φ ∈ joint h (n+2) z w := ⟨LinearMap.mem_ker.mpr h₁,LinearMap.mem_ker.mpr h₂⟩
  rwa [hz] at hh

lemma joint_cost (h : TwoQuditOp 3) (n : ℕ) (z w : V) :
    Module.finrank ℂ (D h (n+2) z) ≤
      Module.finrank ℂ (restrictFirst h (n+1) (image h w)) +
        Module.finrank ℂ (joint h (n+2) z w) := by
  have hh := rank_map_ker (D h (n+2) z) (cut h (n+1) w)
  have hs : (D h (n+2) z).map (cut h (n+1) w) ≤ restrictFirst h (n+1) (image h w) := by
    rintro _ ⟨Φ,_,rfl⟩
    exact cut_image_mem _ _
  exact hh.ge.trans (Nat.add_le_add_right (Submodule.finrank_mono hs) _)

lemma cubic_cost (h : TwoQuditOp 3) (z w : V) (hj : joint h 3 z w = ⊥) :
    Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤
      Module.finrank ℂ (restrictFirst h 2 (image h z)) +
      Module.finrank ℂ (restrictFirst h 2 (image h w)) := by
  have he := joint_cost h 1 z w
  rw [hj,finrank_bot,add_zero] at he
  exact (cut_growth h 1 z).trans (Nat.add_le_add_left he _)

lemma fiber_terminal (h : TwoQuditOp 3) {b : V} (hb : b ≠ 0) (ht : ¬ HasSucc h b)
    (n : ℕ) : fiber h (n+2) b = ⊥ := by
  have h₁ : succ h b = ⊥ := by
    apply le_antisymm _ bot_le
    exact fun v hv => (show v = 0 from Classical.byContradiction fun h₀ => ht ⟨v,h₀,hv⟩)
  have he := fiber_rank h n hb
  rw [h₁,restrict_bot,finrank_bot] at he
  exact (Submodule.eq_of_le_of_finrank_eq bot_le (by rw [finrank_bot]; exact he.symm)).symm

lemma fiber_one_step (h : TwoQuditOp 3) {v b : V} (hv : v ≠ 0)
    (hs : succ h v ≤ ray b) (hb : b ≠ 0) (ht : ¬ HasSucc h b) (n : ℕ) :
    fiber h (n+3) v = ⊥ := by
  have hh := restrict_mono (h := h) hs (n+2)
  have h₀ : restrictFirst h (n+2) (succ h v) = ⊥ :=
    le_bot_iff.mp (hh.trans (fiber_terminal h hb ht n).le)
  have he := fiber_rank h (n+1) hv
  rw [h₀,finrank_bot] at he
  exact (Submodule.eq_of_le_of_finrank_eq bot_le (by rw [finrank_bot]; exact he.symm)).symm

lemma front_zero {Φ : GroundSpace1DOpenQ h (n+2)}
    (hc : ∀ a, (⟨QEnd.front Φ.val a,cons_mem_groundSpace1DOpenQ Φ.property a⟩ :
      GroundSpace1DOpenQ h (n+1)) = 0) : Φ = 0 := by
  apply Subtype.ext
  funext t
  have ht := congrFun (congrArg Subtype.val (hc (t 0))) (Fin.tail t)
  change Φ.val (Fin.cons (t 0) (Fin.tail t)) = 0 at ht
  rwa [Fin.cons_self_tail] at ht

lemma terminal_rows {Φ : GroundSpace1DOpenQ h (n+3)}
    (hb : b ≠ 0) (ht : ¬ HasSucc h b)
    (he : ∀ t i, rowAt i (firstPair Φ.val t) ∈ ray b) : Φ = 0 := by
  apply front_zero
  intro a
  let Ψ : GroundSpace1DOpenQ h (n+2) :=
    ⟨QEnd.front Φ.val a,cons_mem_groundSpace1DOpenQ Φ.property a⟩
  have hΨ : Ψ ∈ fiber h (n+2) b := mem_first.mpr (fun t => he t a)
  rw [fiber_terminal h hb ht n,Submodule.mem_bot] at hΨ
  exact hΨ

lemma terminal_cut (hb : b ≠ 0) (ht : ¬ HasSucc h b)
    (he : ∀ M ∈ inLeft h z, ∀ i, rowAt i M ∈ ray b) : D h 3 z = ⊥ := by
  apply le_antisymm _ bot_le
  intro Φ hm
  apply terminal_rows (n := 0) hb ht
  intro t i
  have hh := D_first_pair (n := 1) hm t
  rw [pencil_eq_first] at hh
  exact he _ hh i

lemma joint_terminal (hb : b ≠ 0) (ht : ¬ HasSucc h b)
    (he : ∀ M ∈ inLeft h z, firstEval w M = 0 → ∀ i, rowAt i M ∈ ray b) :
    joint h 3 z w = ⊥ := by
  apply le_antisymm _ bot_le
  intro Φ hm
  apply terminal_rows (n := 0) hb ht
  intro t i
  have h₁ := D_first_pair (n := 1) (z := z) hm.1 t
  have h₂ := D_first_pair (n := 1) (z := w) hm.2 t
  rw [pencil_eq_first] at h₁ h₂
  exact he _ h₁ (LinearMap.mem_ker.mp h₂.2) i

lemma fourth_of_joint {v : V} (hv : v ≠ 0) (hs : succ h v ≤ ray b)
    (hb : b ≠ 0) (ht : ¬ HasSucc h b) (hj : joint h 3 z w = ⊥)
    (hi : image h z ⊓ image h w ≤ ray v) : dim h 4 = 0 := by
  have h₁ := restrict_mono (h := h) hi 3
  have h₂ : restrictFirst h 3 (image h z ⊓ image h w) = ⊥ :=
    le_bot_iff.mp (h₁.trans (fiber_one_step h hv hs hb ht 0).le)
  exact (dim_zero_iff _ _).mpr ⟨_,sum_zero (n := 2) (joint_step (n := 2) hj) h₂⟩


lemma bound_at_terminal {B : Plane} (hb : b ≠ 0) (ht : ¬ HasSucc h b) (hm : b ∈ B.space) :
    Module.finrank ℂ (restrictFirst h 2 B.space) ≤ 3 := by
  obtain ⟨z,hz,he⟩ := B.equation
  rw [he,restrict_dim_two]
  by_contra! hr
  exact ht (rank_four_sources hz hr hb (LinearMap.mem_ker.mp (he ▸ hm)))

lemma bound_off_both (P : BranchPair h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hi : P.a ∉ P.X) {B : Plane} (ha : P.a ∉ B.space) (hx : P.X ≠ B.space) :
    Module.finrank ℂ (restrictFirst h 2 B.space) = 2 := by
  obtain ⟨z,_,he⟩ := B.equation
  rw [he,restrict_dim_two]
  apply P.left_rank_two hk hi
  · exact fun hz => ha (he.symm ▸ LinearMap.mem_ker.mpr hz)
  · intro hle
    rw [← he] at hle
    exact hx (Submodule.eq_of_le_of_finrank_eq hle (P.in_dim.trans B.rank.symm))

lemma plane_intersection_line (A B : Plane) (hne : A.space ≠ B.space) {v : V}
    (hv : v ≠ 0) (ha : v ∈ A.space) (hb : v ∈ B.space) :
    A.space ⊓ B.space = ray v := by
  apply eq_line_of_rank_le_one (S := A.space ⊓ B.space) _ hv ⟨ha,hb⟩
  have hlt : A.space ⊓ B.space < A.space := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro he
    have hle : A.space ≤ B.space := he.ge.trans inf_le_right
    exact hne (Submodule.eq_of_le_of_finrank_eq hle (A.rank.trans B.rank.symm))
  have hr := Submodule.finrank_lt_finrank_of_lt hlt
  rw [A.rank] at hr
  exact Nat.le_of_lt_succ hr

lemma double_rank_three (hk : Module.finrank ℂ (opKerQ h) = 5) {z : V}
    (hr : Module.finrank ℂ (image h z) = 2) : Module.finrank ℂ (inLeft h z) = 3 := by
  have he := left_plus_image h z
  unfold image at hr
  rw [hk,hr] at he
  omega

lemma first_full_zero (P : BranchPair h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (ht : ¬ HasSucc h P.b) {z : V} (he : P.X = LinearMap.ker (ev z))
    (hfull : image h z = ⊤) : D h 3 z = ⊥ := by
  have hr := left_plus_image h z
  unfold image at hfull
  rw [hfull,finrank_top,Module.finrank_fin_fun,hk] at hr
  have hh := Submodule.eq_of_le_of_finrank_eq (P.left_Xb he.le)
    (P.Xb_rank.trans (by omega))
  apply terminal_cut P.hb ht
  intro M hm i
  rw [← hh] at hm
  obtain ⟨x,_,rfl⟩ := hm
  exact Submodule.mem_span_singleton.mpr ⟨x i,rfl⟩

lemma first_full_bound (P : BranchPair h) (hk : Module.finrank ℂ (opKerQ h) = 5)
    (ht : ¬ HasSucc h P.b) {z : V} (he : P.X = LinearMap.ker (ev z))
    (hfull : image h z = ⊤) :
    dim h 4 = 0 ∧ Module.finrank ℂ (GroundSpace1DOpenQ h 3) ≤ 5 := by
  have hz := first_full_zero P hk ht he hfull
  refine ⟨(dim_zero_iff h 4).mpr ⟨z,D_vanish_step h (by decide) hz⟩,?_⟩
  have h₁ := growth_bound h 2 z
  rw [hz,finrank_bot,add_zero,finrank_groundSpace1DOpenQ_two_eq_opKerQ,hk] at h₁
  exact h₁

lemma pair_image_or_full (P : BranchPair h) {z : V} (hz : ev z P.a ≠ 0) :
    image h z = P.Y ∨ image h z = ⊤ := by
  have hs : P.Y ≤ image h z := P.left_Y hz
  by_cases he : image h z ≤ P.Y
  · exact Or.inl (le_antisymm he hs)
  obtain ⟨v,hm,ho⟩ := Set.not_subset.mp (show ¬ (image h z : Set V) ⊆ P.Y from he)
  exact Or.inr (full_of_outside P.out_dim hs hm ho)

lemma pair_image_rank (P : BranchPair h) {z : V} (hz : ev z P.a ≠ 0) :
    2 ≤ Module.finrank ℂ (image h z) :=
  P.out_dim.ge.trans (Submodule.finrank_mono (P.left_Y hz))

lemma image_mono_left (h : TwoQuditOp 3) (z w : V) :
    (inLeft h z).map (firstEval w) ≤ image h w :=
  Submodule.map_mono inf_le_left

lemma via_left (h : TwoQuditOp 3) (z w : V) (x : V) (hx : x ∈ (inLeft h z).map (firstEval w)) :
    x ∈ image h w := image_mono_left h z w hx


lemma image_contains (h : TwoQuditOp 3) (w : V) {M : Pair} (hm : M ∈ opKerQ h) :
    firstEval w M ∈ image h w := ⟨_,hm,rfl⟩

lemma image_of_zero {h : TwoQuditOp 3} {w : V} (he : w = 0) : image h w = ⊥ := by
  apply le_antisymm _ bot_le
  rintro _ ⟨M,_,rfl⟩
  change firstEval w M = 0
  ext i
  simp [firstEval,he]

end
end QFront
end PU2
