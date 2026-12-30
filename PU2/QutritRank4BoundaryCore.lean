module

public import PU2.QutritRank4EdgeAndG3Ge7

@[expose] public section


/-!
# Single-boundary restriction

A restriction by the hyperplane cut out by z is the kernel of contraction
on the first letter by z. Its generic dimension is the minimum of these
nullities. We keep the same letter during propagation. The dimension and
surjectivity results in this file allow any local dimension.
-/

namespace PU2
namespace QBoundary

open scoped BigOperators Matrix

noncomputable section

variable {d : ℕ}

/-- The canonical evaluation pairing of the degree-n word quotient with
the open ground space. -/
def pair (h : TwoQuditOp d) (n : ℕ) :
    QuadAlg (rowSpaceQ h) n →ₗ[ℂ] Module.Dual ℂ (GroundSpace1DOpenQ h n) :=
  Submodule.liftQ (QuadIdeal (rowSpaceQ h) n)
    { toFun := fun v =>
        { toFun := fun Φ => v ⬝ᵥ Φ.val
          map_add' := fun _ _ => by simp [dotProduct_add]
          map_smul' := fun _ _ => by simp [dotProduct_smul] }
      map_add' := fun _ _ => by ext Φ; simp [add_dotProduct]
      map_smul' := fun _ _ => by ext Φ; simp [smul_dotProduct] }
    (fun _ hv => by
      rw [LinearMap.mem_ker]
      ext Φ
      exact dotProduct_eq_zero_of_mem_quadIdeal h hv Φ.2)

lemma pair_mk (h : TwoQuditOp d) (n : ℕ) (v : QState d (Fin n))
    (Φ : GroundSpace1DOpenQ h n) :
    pair h n ((QuadIdeal (rowSpaceQ h) n).mkQ v) Φ = v ⬝ᵥ Φ.val := rfl

lemma pair_injective (h : TwoQuditOp d) (n : ℕ) : Function.Injective (pair h n) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (QuadIdeal (rowSpaceQ h) n) u
  change Submodule.Quotient.mk (p := QuadIdeal (rowSpaceQ h) n) v = 0
  rw [Submodule.Quotient.mk_eq_zero]
  by_contra hnm
  obtain ⟨Φ,hΦ,hn⟩ := exists_groundState_dot_ne_zero h hnm
  exact hn (LinearMap.congr_fun hu ⟨Φ,hΦ⟩)

lemma pair_surjective (h : TwoQuditOp d) (n : ℕ) : Function.Surjective (pair h n) := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [LinearMap.finrank_range_of_inj (pair_injective h n), Subspace.dual_finrank_eq,
    finrank_groundSpace1DOpenQ_eq_finrank_quadAlg]

def duality (h : TwoQuditOp d) (n : ℕ) :
    QuadAlg (rowSpaceQ h) n ≃ₗ[ℂ] Module.Dual ℂ (GroundSpace1DOpenQ h n) :=
  LinearEquiv.ofBijective (pair h n) ⟨pair_injective h n, pair_surjective h n⟩

/-- First-site contraction with output in the preceding ground space. -/
def cut (h : TwoQuditOp d) (n : ℕ) (z : Qudit d) :
    GroundSpace1DOpenQ h (n+1) →ₗ[ℂ] GroundSpace1DOpenQ h n where
  toFun Φ := ⟨fun t => ∑ a : Fin d, z a * Φ.val (Fin.cons a t), by
    have heq : (fun t : Fin n → Fin d => ∑ a : Fin d, z a * Φ.val (Fin.cons a t)) =
        ∑ a : Fin d, z a • (fun t : Fin n → Fin d => Φ.val (Fin.cons a t)) := by
      ext t
      simp [Finset.sum_apply]
    rw [heq]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
      (cons_mem_groundSpace1DOpenQ Φ.2 a)⟩
  map_add' _ _ := Subtype.ext (by ext t; simp [mul_add, Finset.sum_add_distrib])
  map_smul' _ _ := Subtype.ext (by
    ext t
    simp [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring)

lemma cut_apply (h : TwoQuditOp d) (n : ℕ) (z : Qudit d)
    (Φ : GroundSpace1DOpenQ h (n+1)) (t : Fin n → Fin d) :
    (cut h n z Φ).val t = ∑ a : Fin d, z a * Φ.val (Fin.cons a t) := rfl

lemma pair_mul (h : TwoQuditOp d) (n : ℕ) (z : Qudit d)
    (u : QuadAlg (rowSpaceQ h) n) (Φ : GroundSpace1DOpenQ h (n+1)) :
    pair h (n+1) (algMulL (rowSpaceQ h) n z u) Φ = pair h n u (cut h n z Φ) := by
  obtain ⟨v,rfl⟩ := Submodule.mkQ_surjective (QuadIdeal (rowSpaceQ h) n) u
  rw [algMulL_mkQ, pair_mk, pair_mk]
  simp only [dotProduct, mulLQ, cut_apply, LinearMap.coe_mk, AddHom.coe_mk]
  let e : (Fin (n+1) → Fin d) ≃ Fin d × (Fin n → Fin d) :=
    { toFun := fun s => (s 0, Fin.tail s)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun s => Fin.cons_self_tail s
      right_inv := fun p => by ext <;> simp }
  rw [Fintype.sum_equiv e _ (fun p => z p.1 * v p.2 * Φ.val (Fin.cons p.1 p.2)) (fun s => by
      simp [e, Fin.cons_self_tail])]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Every functional on the image of an injective cut extends to the ambient space. -/
lemma mul_surj_of_cut_inj (h : TwoQuditOp d) (n : ℕ) (z : Qudit d)
    (hinj : Function.Injective (cut h n z)) :
    Function.Surjective (algMulL (rowSpaceQ h) n z) := by
  intro v
  let e := LinearEquiv.ofInjective (cut h n z) hinj
  let φ := (pair h (n+1) v).comp e.symm.toLinearMap
  obtain ⟨g,hg⟩ := φ.exists_extend
  obtain ⟨u,hu⟩ := pair_surjective h n g
  refine ⟨u,pair_injective h (n+1) ?_⟩
  apply LinearMap.ext
  intro Φ
  rw [pair_mul, hu]
  have he := LinearMap.congr_fun hg (e Φ)
  change g (cut h n z Φ) = pair h (n+1) v (e.symm (e Φ)) at he
  rwa [LinearEquiv.symm_apply_apply] at he

lemma cut_inj_of_mul_surj (h : TwoQuditOp d) (n : ℕ) (z : Qudit d)
    (hs : Function.Surjective (algMulL (rowSpaceQ h) n z)) :
    Function.Injective (cut h n z) := by
  rw [injective_iff_map_eq_zero]
  intro Φ hx
  apply Subtype.ext
  funext t
  obtain ⟨u,hu⟩ := hs ((QuadIdeal (rowSpaceQ h) (n+1)).mkQ (Pi.single t 1))
  have he := pair_mul h n z u Φ
  rw [hu, pair_mk, hx, map_zero] at he
  simpa [dotProduct, Pi.single_apply] using he

/-- The space of ground states whose first site is in the hyperplane
annihilated by z. The length index here is the actual number of sites. -/
def D (h : TwoQuditOp d) (m : ℕ) (z : Qudit d) :
    Submodule ℂ (GroundSpace1DOpenQ h m) :=
  match m with
  | 0 => ⊤
  | n+1 => LinearMap.ker (cut h n z)

lemma D_succ (h : TwoQuditOp d) (n : ℕ) (z : Qudit d) :
    D h (n+1) z = LinearMap.ker (cut h n z) := rfl

lemma mem_D_iff (h : TwoQuditOp d) (n : ℕ) (z : Qudit d)
    (Φ : GroundSpace1DOpenQ h (n+1)) :
    Φ ∈ D h (n+1) z ↔ ∀ t : Fin n → Fin d, ∑ a, z a * Φ.val (Fin.cons a t) = 0 := by
  rw [D_succ, LinearMap.mem_ker]
  exact ⟨fun he t => congrFun (congrArg Subtype.val he) t, fun he => Subtype.ext (funext he)⟩

lemma D_eq_bot_iff (h : TwoQuditOp d) (n : ℕ) (z : Qudit d) :
    D h (n+1) z = ⊥ ↔ Function.Surjective (algMulL (rowSpaceQ h) n z) := by
  rw [D_succ, LinearMap.ker_eq_bot]
  exact ⟨mul_surj_of_cut_inj h n z, cut_inj_of_mul_surj h n z⟩

lemma cut_rank_nullity (h : TwoQuditOp d) (n : ℕ) (z : Qudit d) :
    Module.finrank ℂ (LinearMap.range (cut h n z)) + Module.finrank ℂ (D h (n+1) z) =
      Module.finrank ℂ (GroundSpace1DOpenQ h (n+1)) :=
  LinearMap.finrank_range_add_finrank_ker _

lemma growth_bound (h : TwoQuditOp d) (n : ℕ) (z : Qudit d) :
    Module.finrank ℂ (GroundSpace1DOpenQ h (n+1)) ≤
      Module.finrank ℂ (GroundSpace1DOpenQ h n) + Module.finrank ℂ (D h (n+1) z) := by
  rw [← cut_rank_nullity h n z]
  exact Nat.add_le_add_right (Submodule.finrank_le _) _


/-- Generic restricted dimension. This is the minimum nullity, using
the same field as the chain, without choosing a preferred basis. -/
def dim (h : TwoQuditOp d) (n : ℕ) : ℕ :=
  sInf (Set.range fun z : Qudit d => Module.finrank ℂ (D h n z))

lemma dim_le (h : TwoQuditOp d) (n : ℕ) (z : Qudit d) :
    dim h n ≤ Module.finrank ℂ (D h n z) :=
  Nat.sInf_le (Set.mem_range_self z)

lemma exists_dim_eq (h : TwoQuditOp d) (n : ℕ) :
    ∃ z : Qudit d, Module.finrank ℂ (D h n z) = dim h n :=
  Nat.sInf_mem (Set.range_nonempty _)

lemma dim_zero_iff (h : TwoQuditOp d) (n : ℕ) :
    dim h n = 0 ↔ ∃ z : Qudit d, D h n z = ⊥ := by
  constructor
  · intro he
    obtain ⟨z,hz⟩ := exists_dim_eq h n
    refine ⟨z, ?_⟩
    exact (Submodule.eq_of_le_of_finrank_eq (bot_le : (⊥ : Submodule ℂ (GroundSpace1DOpenQ h n)) ≤ D h n z)
      (by rw [finrank_bot, hz, he])).symm
  · rintro ⟨z,hz⟩
    have he := dim_le h n z
    rw [hz, finrank_bot] at he
    exact Nat.eq_zero_of_le_zero he

lemma growth_bound_generic (h : TwoQuditOp d) (n : ℕ) :
    Module.finrank ℂ (GroundSpace1DOpenQ h (n+1)) ≤
      Module.finrank ℂ (GroundSpace1DOpenQ h n) + dim h (n+1) := by
  obtain ⟨z,hz⟩ := exists_dim_eq h (n+1)
  rw [← hz]
  exact growth_bound h n z

lemma D_vanish_step (h : TwoQuditOp d) {m : ℕ} (hm : 2 ≤ m) {z : Qudit d}
    (hz : D h m z = ⊥) : D h (m+1) z = ⊥ := by
  obtain ⟨n,rfl⟩ : ∃ n, m = n+1 := ⟨m-1,by omega⟩
  rw [D_eq_bot_iff] at hz ⊢
  exact algMulL_surjective_succ (by omega) _ _ hz

lemma D_vanish_of_le (h : TwoQuditOp d) {m n : ℕ} (hm : 2 ≤ m)
    (hmn : m ≤ n) {z : Qudit d} (hz : D h m z = ⊥) : D h n z = ⊥ := by
  induction n, hmn using Nat.le_induction with
  | base => exact hz
  | succ n hn ih => exact D_vanish_step h (by omega) ih

lemma dim_zero_of_le (h : TwoQuditOp d) {m n : ℕ} (hm : 2 ≤ m)
    (hmn : m ≤ n) (hd : dim h m = 0) : dim h n = 0 := by
  obtain ⟨z,hz⟩ := (dim_zero_iff h m).mp hd
  exact (dim_zero_iff h n).mpr ⟨z, D_vanish_of_le h hm hmn hz⟩

/-- Strict descent starts at any vanishing restriction of positive degree
at least two. Ground-space positivity is only needed at the initial term. -/
theorem strict_drop (h : TwoQuditOp d) {m : ℕ} (hm : 2 ≤ m)
    (hd : dim h m = 0) (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hp : IsFF1DOpenQ h m) :
    Module.finrank ℂ (GroundSpace1DOpenQ h (m+1)) <
      Module.finrank ℂ (GroundSpace1DOpenQ h m) := by
  obtain ⟨z,hz⟩ := (dim_zero_iff h m).mp hd
  have hsurj : Function.Surjective (algMulL (rowSpaceQ h) (m-1) z) := by
    obtain ⟨n,rfl⟩ : ∃ n, m = n+1 := ⟨m-1,by omega⟩
    exact (D_eq_bot_iff h n z).mp hz
  by_contra! hle
  exact hn (two_step_twisted_assoc_plateau hm h
    ((isFF1DOpenQ_iff_finrank_pos h m).mp hp) z hsurj hle).2

/-- A surviving word of length n spends one dimension at every step
from a vanishing boundary through n. -/
theorem tail_cost (h : TwoQuditOp d) {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (hd : dim h m = 0) (hn : ¬ ∀ L, IsFF1DOpenQ h L) (hp : IsFF1DOpenQ h n) :
    Module.finrank ℂ (GroundSpace1DOpenQ h n) + n ≤
      Module.finrank ℂ (GroundSpace1DOpenQ h m) + m := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hle ih =>
    have hf : IsFF1DOpenQ h n := isFF1DOpenQ_mono (by omega) hp
    have hl := strict_drop h (m := n) (by omega) (dim_zero_of_le h hm hle hd) hn hf
    specialize ih hf
    omega

theorem cutoff (h : TwoQuditOp d) {m n : ℕ} (hm : 2 ≤ m) (hd : dim h m = 0)
    (hc : m + Module.finrank ℂ (GroundSpace1DOpenQ h m) ≤ n)
    (hp : IsFF1DOpenQ h n) : ∀ L, IsFF1DOpenQ h L := by
  by_contra hn
  have he := tail_cost h (n := n) hm (by omega) hd hn hp
  have hp' := (isFF1DOpenQ_iff_finrank_pos h n).mp hp
  omega


/-- Slicing the last site before or after a first-site contraction
gives exactly the same coordinate. -/
lemma snoc_cons {n : ℕ} (t : Fin n → Fin d) (a c : Fin d) :
    Fin.snoc (α := fun _ => Fin d) (Fin.cons a t) c = Fin.cons a (Fin.snoc t c) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · have h0 : Fin.snoc (α := fun _ => Fin d) (Fin.cons a t) c 0 =
        (Fin.cons (α := fun _ => Fin d) a t) 0 :=
      Fin.snoc_castSucc (α := fun _ => Fin d) c (Fin.cons a t) 0
    rw [h0, Fin.cons_zero, Fin.cons_zero]
  · intro j
    rw [Fin.cons_succ]
    refine Fin.lastCases ?_ ?_ j
    · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
    · intro i
      rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.cons_succ, Fin.snoc_castSucc]

def dropLast (h : TwoQuditOp d) (n : ℕ) (c : Fin d) :
    GroundSpace1DOpenQ h (n+1) →ₗ[ℂ] GroundSpace1DOpenQ h n where
  toFun Φ := ⟨fun t => Φ.val (Fin.snoc t c), snoc_mem_groundSpace1DOpenQ Φ.2 c⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma cut_dropLast (h : TwoQuditOp d) (n : ℕ) (z : Qudit d) (c : Fin d)
    (Φ : GroundSpace1DOpenQ h (n+2)) :
    cut h n z (dropLast h (n+1) c Φ) = dropLast h n c (cut h (n+1) z Φ) := by
  apply Subtype.ext
  funext t
  change (∑ a : Fin d, z a * Φ.val (Fin.snoc (Fin.cons a t) c)) =
    ∑ a : Fin d, z a * Φ.val (Fin.cons a (Fin.snoc t c))
  simp only [snoc_cons]

/-- On an already constrained word, all last slices satisfy the shorter
restriction exactly when the full word satisfies the longer restriction. -/
lemma D_slices (h : TwoQuditOp d) (n : ℕ) (z : Qudit d)
    (Φ : GroundSpace1DOpenQ h (n+2)) :
    Φ ∈ D h (n+2) z ↔ ∀ c : Fin d, dropLast h (n+1) c Φ ∈ D h (n+1) z := by
  simp only [D_succ, LinearMap.mem_ker, cut_dropLast]
  constructor
  · intro hΦ c
    rw [hΦ, map_zero]
  · intro hΦ
    apply Subtype.ext
    funext t
    have he := congrFun (congrArg Subtype.val (hΦ (t (Fin.last n)))) (Fin.init t)
    change (cut h (n+1) z Φ).val (Fin.snoc (Fin.init t) (t (Fin.last n))) = 0 at he
    rwa [Fin.snoc_init_self] at he

/-- A surjective restriction one degree up bounds the joint span of
all last slices by the image of the preceding cut. -/
theorem dropLast_range_le (h : TwoQuditOp d) (n : ℕ) (z : Qudit d)
    (hs : Function.Surjective (cut h (n+1) z)) (c : Fin d) :
    LinearMap.range (dropLast h n c) ≤ LinearMap.range (cut h n z) := by
  rintro _ ⟨Φ,rfl⟩
  obtain ⟨Ψ,rfl⟩ := hs Φ
  exact ⟨dropLast h (n+1) c Ψ, cut_dropLast h n z c Ψ⟩

end
end QBoundary
end PU2
