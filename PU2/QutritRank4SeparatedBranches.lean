module

public import PU2.QutritRank4FrontSpaces

@[expose] public section


/-!
# Propagating a direct sum of first-site restrictions

Suppose a family of first-site restrictions is independent at length
two and spans at length three. Then it gives a direct sum at every
greater length. To see this, split every last slice and reassemble the
components. A possible defect in the last bond lies in a shorter
direct sum. Its total is zero, hence every separate defect vanishes.
This accounts for arbitrary entangled continuations.
-/

namespace PU2
namespace QFront
open scoped BigOperators Matrix
open QBoundary QBranch

noncomputable section

variable {ι : Type} [Fintype ι] {E : Type} [AddCommGroup E] [Module ℂ E]

def Separated (A : ι → Submodule ℂ E) : Prop :=
  ∀ x : ι → E, (∀ i, x i ∈ A i) → (∑ i, x i) = 0 → ∀ i, x i = 0

def Spanning (A : ι → Submodule ℂ E) : Prop :=
  ∀ v : E, ∃ x : ι → E, (∀ i, x i ∈ A i) ∧ ∑ i, x i = v

def combine (A : ι → Submodule ℂ E) : ((i : ι) → ↥(A i)) →ₗ[ℂ] E where
  toFun x := ∑ i, (x i).val
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum]

variable {A : ι → Submodule ℂ E}

lemma Separated.injective (hs : Separated A) : Function.Injective (combine A) := by
  rw [injective_iff_map_eq_zero]
  intro x he
  have hn := hs (fun i => (x i).val) (fun i => (x i).property) he
  exact funext fun i => Subtype.ext (hn i)

lemma Spanning.surjective (hs : Spanning A) : Function.Surjective (combine A) := by
  intro v
  obtain ⟨x,hm,he⟩ := hs v
  exact ⟨fun i => ⟨x i,hm i⟩,he⟩

lemma spanning_of_surjective (hs : Function.Surjective (combine A)) : Spanning A := by
  intro v
  obtain ⟨x,hx⟩ := hs v
  exact ⟨fun i => (x i).val,fun i => (x i).property,hx⟩

lemma combined_rank [FiniteDimensional ℂ E] (A : ι → Submodule ℂ E) :
    Module.finrank ℂ ((i : ι) → ↥(A i)) = ∑ i, Module.finrank ℂ (A i) :=
  by rw [Module.finrank_pi_fintype]

lemma Separated.rank_le [FiniteDimensional ℂ E] (hs : Separated A) :
    ∑ i, Module.finrank ℂ (A i) ≤ Module.finrank ℂ E := by
  rw [← combined_rank]
  exact LinearMap.finrank_le_finrank_of_injective hs.injective

lemma Separated.span_of_rank [FiniteDimensional ℂ E] (hs : Separated A)
    (hr : ∑ i, Module.finrank ℂ (A i) = Module.finrank ℂ E) : Spanning A := by
  apply spanning_of_surjective
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [LinearMap.finrank_range_of_inj hs.injective,combined_rank,hr]

lemma Separated.rank_eq [FiniteDimensional ℂ E] (hs : Separated A) (ht : Spanning A) :
    Module.finrank ℂ E = ∑ i, Module.finrank ℂ (A i) := by
  rw [← combined_rank]
  exact (LinearEquiv.ofBijective _ ⟨hs.injective,ht.surjective⟩).finrank_eq.symm

variable {d n : ℕ} {h : TwoQuditOp d} {S : ι → Submodule ℂ (Qudit d)}

/-- The restriction family for a given length. -/
abbrev family (h : TwoQuditOp d) (S : ι → Submodule ℂ (Qudit d)) (n : ℕ) :=
  fun i => restrictFirst h n (S i)

lemma separated_step (hs : Separated (family h S (n+1))) :
    Separated (family h S (n+2)) := by
  intro x hx he i
  apply eq_of_drop_eq
  intro a
  have ht := congrArg (dropLast h (n+1) a) he
  rw [map_sum,map_zero] at ht
  rw [map_zero]
  exact hs _ (fun j => first_drop (hx j) a) ht i

lemma separated_later {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hs : Separated (family h S m)) : Separated (family h S n) := by
  induction n, hmn using Nat.le_induction with
  | base => exact hs
  | succ n hn ih =>
    obtain ⟨j,rfl⟩ : ∃ j, n = j+1 := ⟨n-1,by omega⟩
    exact separated_step ih

def defect (h : TwoQuditOp d) (n : ℕ) (j : Fin d × Fin d)
    (f : Fin d → GroundSpace1DOpenQ h (n+1)) : GroundSpace1DOpenQ h n :=
  ∑ p : Fin d × Fin d, h j p • dropLast h n p.1 (f p.2)

lemma defect_mem (S : Submodule ℂ (Qudit d)) (j : Fin d × Fin d)
    {f : Fin d → GroundSpace1DOpenQ h (n+2)}
    (hf : ∀ b, f b ∈ restrictFirst h (n+2) S) :
    defect h (n+1) j f ∈ restrictFirst h (n+1) S :=
  Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (first_drop (hf p.2) p.1)

lemma defect_sum (j : Fin d × Fin d) (f : Fin d → ι → GroundSpace1DOpenQ h (n+1)) :
    ∑ i, defect h n j (fun b => f b i) = defect h n j (fun b => ∑ i, f b i) := by
  unfold defect
  rw [Finset.sum_comm]
  simp only [map_sum,Finset.smul_sum]

lemma split_defect (hs : Separated (family h S (n+1)))
    {Φ : GroundSpace1DOpenQ h (n+3)} {f : Fin d → ι → GroundSpace1DOpenQ h (n+2)}
    (hf : ∀ b i, f b i ∈ family h S (n+2) i)
    (he : ∀ b, ∑ i, f b i = dropLast h (n+2) b Φ) (j : Fin d × Fin d) (i : ι) :
    defect h (n+1) j (fun b => f b i) = 0 := by
  apply hs (fun i => defect h (n+1) j (fun b => f b i))
    (fun i => defect_mem (S i) j (fun b => hf b i)) _ i
  rw [defect_sum]
  simp_rw [he]
  exact last_row Φ j

lemma spanning_step (hs : Separated (family h S (n+1)))
    (ht : Spanning (family h S (n+2))) : Spanning (family h S (n+3)) := by
  intro Φ
  choose f hf he using (fun b => ht (dropLast h (n+2) b Φ))
  have hm (i : ι) : assemble (fun b => f b i) ∈ GroundSpace1DOpenQ h (n+3) :=
    assemble_gs _ (fun j => split_defect hs hf he j i)
  let x : ι → GroundSpace1DOpenQ h (n+3) := fun i => ⟨_,hm i⟩
  have hd (b : Fin d) (i : ι) : dropLast h (n+2) b (x i) = f b i :=
    assemble_drop _ (hm i) b
  refine ⟨x,?_,?_⟩
  · intro i
    apply first_assemble
    intro b
    rw [hd]
    exact hf b i
  · apply eq_of_drop_eq
    intro b
    rw [map_sum]
    simp only [hd,he]

theorem spanning_later {m : ℕ} (hm : 1 ≤ m) (hmn : m+1 ≤ n)
    (hs : Separated (family h S m)) (ht : Spanning (family h S (m+1))) :
    Spanning (family h S n) := by
  induction n, hmn using Nat.le_induction with
  | base => exact ht
  | succ n hn ih =>
    obtain ⟨j,rfl⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
    exact spanning_step (separated_later hm (by omega) hs) ih

/-- Separation in degree m and the count in degree m+1 suffice. -/
theorem rank_formula {m : ℕ} (hm : 1 ≤ m) (hmn : m+1 ≤ n)
    (hs : Separated (family h S m))
    (ht : ∑ i, Module.finrank ℂ (restrictFirst h (m+1) (S i)) =
      Module.finrank ℂ (GroundSpace1DOpenQ h (m+1))) :
    Module.finrank ℂ (GroundSpace1DOpenQ h n) =
      ∑ i, Module.finrank ℂ (restrictFirst h n (S i)) := by
  have h₀ := separated_later hm (by omega : m ≤ m+1) hs
  have h₁ := spanning_later hm hmn hs (h₀.span_of_rank ht)
  exact (separated_later hm (by omega : m ≤ n) hs).rank_eq h₁

lemma firstPair_restricted {S : Submodule ℂ (Qudit d)} {Φ : GroundSpace1DOpenQ h (n+2)}
    (hΦ : Φ ∈ restrictFirst h (n+2) S) (t : Fin n → Fin d) :
    firstPair Φ.val t ∈ opKerQ h ⊓ tensorSubspace S ⊤ := by
  refine ⟨firstPair_mem Φ.property _,?_⟩
  apply (mem_tensorSubspace_iff_slices S ⊤ _).mpr
  exact ⟨fun b => mem_first.mp hΦ (Fin.cons b t),fun _ => trivial⟩

def localParts (h : TwoQuditOp d) (S : ι → Submodule ℂ (Qudit d)) :=
  fun i => opKerQ h ⊓ tensorSubspace (S i) ⊤

lemma local_separates (hs : Separated (localParts h S)) :
    Separated (family h S 2) := by
  intro x hx he i
  have hm (j : ι) : asPair h (x j) ∈ localParts h S j := by
    refine ⟨asPair_mem _ _,?_⟩
    apply (mem_tensorSubspace_iff_slices (S j) ⊤ _).mpr
    constructor
    · intro b
      have hc (a : Fin d) : (![a,b] : Fin 2 → Fin d) = Fin.cons a ![b] := by
        ext k
        fin_cases k <;> rfl
      have hh : (fun a => asPair h (x j) (a,b)) = letter (x j).val ![b] :=
        funext fun a => congrArg (x j).val (hc a)
      rw [hh]
      exact mem_first.mp (hx j) _
    · exact fun _ => trivial
  have hh := congrArg (asPair h) he
  rw [map_sum,map_zero] at hh
  apply asPair_injective
  rw [map_zero]
  exact hs _ hm hh i

lemma local_restrict_rank (h : TwoQuditOp d) (S : Submodule ℂ (Qudit d)) :
    Module.finrank ℂ (restrictFirst h 2 S) =
      Module.finrank ℂ ↥(opKerQ h ⊓ tensorSubspace S ⊤) := by
  have he : (restrictFirst h 2 S).map (asPair h) = opKerQ h ⊓ tensorSubspace S ⊤ := by
    have hc (a b : Fin d) : (![a,b] : Fin 2 → Fin d) = Fin.cons a ![b] := by
      ext k
      fin_cases k <;> rfl
    have hh (Φ : GroundSpace1DOpenQ h 2) (b : Fin d) :
        (fun a => asPair h Φ (a,b)) = letter Φ.val ![b] :=
      funext fun a => congrArg Φ.val (hc a b)
    apply le_antisymm
    · rintro _ ⟨Φ,hΦ,rfl⟩
      refine ⟨asPair_mem _ _,?_⟩
      apply (mem_tensorSubspace_iff_slices S ⊤ _).mpr
      exact ⟨fun b => (hh _ b).symm ▸ mem_first.mp hΦ _,fun _ => trivial⟩
    · rintro M ⟨hm,hs⟩
      obtain ⟨Φ,rfl⟩ := (asPair_range h ▸ hm : M ∈ LinearMap.range (asPair h))
      have hs' := (mem_tensorSubspace_iff_slices S ⊤ _).mp hs
      refine ⟨Φ,mem_first.mpr ?_,rfl⟩
      intro t
      have ht : t = ![t 0] := by ext j; fin_cases j; rfl
      rw [ht,← hh]
      exact hs'.1 _
  rw [← he]
  exact ((restrictFirst h 2 S).equivMapOfInjective _ (asPair_injective h)).finrank_eq

lemma split_local_product {k : TwoQuditOp 3} {u : V} {M : Pair}
    (hm : M ∈ opKerQ k ⊓ tensorSubspace (ray u) ⊤) :
    ∃ v ∈ succ k u, M = tensorVecQ u v := by
  have he := (mem_tensorSubspace_iff_slices _ _ _).mp hm.2
  have hv (i : Fin 3) : ∃ c : ℂ, c • u = fun j => M (j,i) :=
    Submodule.mem_span_singleton.mp (he.1 i)
  choose v h using hv
  have hh : M = tensorVecQ u v := by
    funext p
    change M p = u p.1 * v p.2
    rw [mul_comm]
    exact (congrFun (h p.2) p.1).symm
  exact ⟨v,(mem_succ _ _ _).mpr (hh ▸ hm.1),hh⟩

lemma fixed_local_product {k : TwoQuditOp 3} {u v : V} {M : Pair}
    (hs : succ k u = ray v) (hm : M ∈ opKerQ k ⊓ tensorSubspace (ray u) ⊤) :
    ∃ c : ℂ, M = c • tensorVecQ u v := by
  obtain ⟨w,hw,he⟩ := split_local_product hm
  rw [hs] at hw
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨c,he.trans (tensor_scale_right _ _ _)⟩

lemma fixed_local_rank (k : TwoQuditOp 3) {u : V} (hu : u ≠ 0) :
    Module.finrank ℂ ↥(opKerQ k ⊓ tensorSubspace (ray u) ⊤) =
      Module.finrank ℂ (succ k u) := by
  rw [← local_restrict_rank]
  exact (fiber_rank k 0 hu).trans (restrict_one _ _)

lemma separated_of_sources {k : TwoQuditOp 3} {v : ι → V}
    (hi : LinearIndependent ℂ v) : Separated (family k (fun i => ray (v i)) 1) := by
  intro x hx he i
  have hs (j : ι) : ∃ c : ℂ, c • v j = asLetter k (x j) := by
    have hh : asLetter k (x j) = letter (x j).val (![] : Fin 0 → Fin 3) := by
      funext a
      apply congrArg (x j).val
      ext t
      fin_cases t
      rfl
    rw [hh]
    exact Submodule.mem_span_singleton.mp (mem_first.mp (hx j) _)
  choose c hc using hs
  have hz : ∑ j, c j • v j = 0 := by
    simp_rw [hc]
    rw [← map_sum,he,map_zero]
  have ht := Fintype.linearIndependent_iff.mp hi c hz i
  apply asLetter_inj
  rw [map_zero,← hc,ht,zero_smul]

/-- When a basis of sources exhausts the allowed pairs, every longer
space also splits over the separate first directions. -/
theorem basis_split {k : TwoQuditOp 3} {v : ι → V}
    (hi : LinearIndependent ℂ v) (hr : ∑ i, Module.finrank ℂ (succ k (v i)) =
      Module.finrank ℂ (opKerQ k)) (hn : 2 ≤ n) :
    Module.finrank ℂ (GroundSpace1DOpenQ k n) =
      ∑ i, Module.finrank ℂ (fiber k n (v i)) := by
  apply rank_formula (S := fun i => ray (v i)) (m := 1) (by decide) hn
    (separated_of_sources hi)
  have he (i : ι) : Module.finrank ℂ (restrictFirst k 2 (ray (v i))) =
      Module.finrank ℂ (succ k (v i)) :=
    (fiber_rank k 0 (hi.ne_zero i)).trans (restrict_one _ _)
  simp_rw [he]
  exact hr.trans (finrank_groundSpace1DOpenQ_two_eq_opKerQ k).symm


theorem spanning_of_count {m : ℕ} (hm : 1 ≤ m)
    (hs : Separated (family h S m))
    (ht : ∑ i, Module.finrank ℂ (restrictFirst h (m+1) (S i)) =
      Module.finrank ℂ (GroundSpace1DOpenQ h (m+1))) (hn : m+1 ≤ n) :
    Spanning (family h S n) :=
  spanning_later hm hn hs ((separated_later hm (by omega : m ≤ m+1) hs).span_of_rank ht)

theorem pair_count_le (hs : Separated (localParts h S)) (hn : 2 ≤ n) :
    ∑ i, Module.finrank ℂ (restrictFirst h n (S i)) ≤
      Module.finrank ℂ (GroundSpace1DOpenQ h n) :=
  (separated_later (by decide) hn (local_separates hs)).rank_le

theorem spanning_pairs (hs : Separated (localParts h S))
    (ht : ∑ i, Module.finrank ℂ (restrictFirst h 3 (S i)) =
      Module.finrank ℂ (GroundSpace1DOpenQ h 3)) (hn : 3 ≤ n) :
    Spanning (family h S n) :=
  spanning_of_count (m := 2) (by decide) (local_separates hs) ht hn

end
end QFront
end PU2
