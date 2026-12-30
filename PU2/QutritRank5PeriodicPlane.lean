module

public import PU2.QutritRank5PeriodicAlternating
public import PU2.Qutrit2DRecord18Witness
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section


/-!
# The plane of pairs with fixed second factor

The restriction of the quotient product to H = ker(n) in the second
argument takes values in a space of dimension two. Trivializing at a
regular label gives a normalized two-dimensional pencil.
-/
namespace PU2.PeriodicFive

noncomputable section

structure Plane (h : Op) where
  reg : Regular h
  P : Submodule ℂ V3
  dim : 2 ≤ Module.finrank ℂ P
  n : V3
  nz : n ≠ 0
  sub : ∀ p ∈ P, tensorVecQ p n ∈ opKerQ h

variable {h : Op}

lemma triple_tensor (x y z : V3) (a : tensorVecQ x y ∈ opKerQ h)
    (b : tensorVecQ y z ∈ opKerQ h) :
    (fun s : Fin 3 → I3 => x (s 0) * y (s 1) * z (s 2)) ∈ GroundSpace1DOpenQ h 3 := by
  have he : (fun s : Fin 3 → I3 => x (s 0) * y (s 1) * z (s 2)) =
      prodStateQ ![x,y,z] := by
    funext s
    simp [prodStateQ, Fin.prod_univ_succ, mul_assoc]
  rw [he]
  intro i hi
  have hcases : i = 0 ∨ i = 1 := by omega
  rcases hcases with rfl|rfl
  · exact product_edge_of_pair (show (0 : Fin 3) ≠ 1 by decide) a
  · exact product_edge_of_pair (show (1 : Fin 3) ≠ 2 by decide) b

lemma first_last (x z : V3) (Φ : TripleSpace h) :
    firstPair x (last h z Φ).val = lastPair z (first h x Φ).val := by
  funext i
  simp only [firstPair,lastPair,LinearMap.coe_mk,AddHom.coe_mk,first_apply,last_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma covector_repr (f : V3 →ₗ[ℂ] ℂ) (x : V3) :
    dot (fun i => f (unit3 i)) x = f x := by
  rw [functional_ext f x,dot_swap]
  simp [dot_apply,Fin.sum_univ_three]

namespace Plane

abbrev H (D : Plane h) := LinearMap.ker (dot D.n)

lemma hdim (D : Plane h) : Module.finrank ℂ D.H = 2 := dot_kernel D.nz

lemma outside (D : Plane h) : D.n ∉ D.P :=
  fun he => D.reg.dead (isFF1DOpenQ_of_tensorSelf_mem D.nz (D.sub _ he) 6)

lemma no_successor (D : Plane h) (m : V3) (hm : tensorVecQ D.n m ∈ opKerQ h) : m = 0 := by
  obtain ⟨u,hf,_⟩ := D.reg.reg
  let f := (dot u).comp D.P.subtype
  have hk : 0 < Module.finrank ℂ (LinearMap.ker f) := by
    have he := f.finrank_range_add_finrank_ker
    have hl := Submodule.finrank_le (LinearMap.range f)
    rw [Module.finrank_self] at hl
    have hdim := D.dim
    omega
  have : Nontrivial (LinearMap.ker f) := Module.nontrivial_of_finrank_pos hk
  obtain ⟨⟨⟨x,hx⟩,hx'⟩,hne⟩ := exists_ne (0 : LinearMap.ker f)
  have hnx : x ≠ 0 := fun e => hne (Subtype.ext (Subtype.ext e))
  have ex : dot u x = 0 := hx'
  let Φ : TripleSpace h :=
    ⟨_,triple_tensor x D.n m (D.sub x hx) hm⟩
  have hΦ : Φ = 0 := by
    apply hf.1
    rw [map_zero]
    apply Subtype.ext
    funext ⟨a,b⟩
    rw [first_apply]
    change (∑ j, u j * (x j * D.n a * m b)) = 0
    rw [← zero_mul (m b), ← zero_mul (D.n a), ← ex, dot_apply, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hnx
  obtain ⟨j,hj⟩ : ∃ j, D.n j ≠ 0 := Function.ne_iff.mp D.nz
  funext k
  have he : x i * D.n j * m k = 0 := congrFun (congrArg Subtype.val hΦ) ![i,j,k]
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero hi hj)

lemma rank_two (D : Plane h) (x : V3) (hx : x ≠ 0) (hxH : x ∈ D.H) :
    2 ≤ Module.finrank ℂ (LinearMap.range (evalL h x)) := by
  obtain ⟨p,hp,hpx⟩ : ∃ p ∈ D.P, dot x p ≠ 0 := by
    by_contra! h0
    have he : D.P = LinearMap.ker (dot x) :=
      Submodule.eq_of_le_of_finrank_le (fun v hv => LinearMap.mem_ker.mpr (h0 v hv))
        ((dot_kernel hx).le.trans D.dim)
    apply D.outside
    rw [he,LinearMap.mem_ker,dot_swap]
    exact hxH
  have hle : Submodule.span ℂ {D.n} ≤ LinearMap.range (evalL h x) := by
    have hv : dot x p • D.n ∈ LinearMap.range (evalL h x) := by
      refine ⟨⟨_,D.sub p hp⟩,?_⟩
      funext j
      change (∑ i, x i * (p i * D.n j)) = dot x p * D.n j
      simp [dot_apply, Finset.sum_mul, mul_assoc]
    rw [Submodule.span_le, Set.singleton_subset_iff]
    simpa [inv_smul_smul₀ hpx] using
      (LinearMap.range (evalL h x)).smul_mem (dot x p)⁻¹ hv
  by_contra hlt
  have he : Submodule.span ℂ {D.n} = LinearMap.range (evalL h x) := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [finrank_span_singleton D.nz]
    omega
  obtain ⟨u,_,hu⟩ := D.reg.reg
  obtain ⟨M,hM⟩ := D.reg.full_left x hx
  obtain ⟨Φ,rfl⟩ := hu.2 M
  have col (j : I3) : ∃ c : ℂ, c • D.n = firstPair x (last h (unit3 j) Φ).val := by
    rw [← Submodule.mem_span_singleton,he]
    exact ⟨last h (unit3 j) Φ,rfl⟩
  choose m hm using col
  have ht : (first h x Φ).val = tensorVecQ D.n m := by
    funext ⟨i,j⟩
    have hj := congrFun (hm j) i
    rw [first_last] at hj
    simpa [lastPair,unit3,Pi.single_apply,tensorVecQ,mul_comm] using hj.symm
  have hm0 := D.no_successor m (ht ▸ (first h x Φ).property)
  apply hM
  rw [first_last,ht,hm0]
  simp [lastPair,tensorVecQ]
  rfl

/-- The known plane, now as a subspace of the pair space. -/
def includePairs (D : Plane h) : D.P →ₗ[ℂ] PairSpace h where
  toFun p := ⟨_,D.sub p p.property⟩
  map_add' p q := Subtype.ext (by ext i; simp [tensorVecQ,add_mul])
  map_smul' c p := Subtype.ext (by ext i; simp [tensorVecQ,mul_assoc])

lemma include_inj (D : Plane h) : Function.Injective D.includePairs := by
  obtain ⟨j,hj⟩ : ∃ j, D.n j ≠ 0 := Function.ne_iff.mp D.nz
  intro x y he
  apply Subtype.ext
  funext i
  exact mul_right_cancel₀ hj (show x.val i * D.n j = y.val i * D.n j from
    congrFun (congrArg Subtype.val he) (i,j))

abbrev E (D : Plane h) := (LinearMap.range D.includePairs).dualAnnihilator

lemma edim (D : Plane h) : Module.finrank ℂ D.E ≤ 2 := by
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range D.includePairs)
  rw [LinearMap.finrank_range_of_inj D.include_inj,D.reg.pairs] at he
  have hl := D.dim
  unfold E
  omega

/-- The pair product, restricted to the second site hyperplane. -/
def product (D : Plane h) (x : V3) (y : D.H) : D.E :=
  ⟨{ toFun := fun M => pairForm M.val x y.val
     map_add' := fun A B => pairForm_add A.val B.val _ _
     map_smul' := fun c A => pairForm_mul c A.val _ _ },
    by
      rw [E,Submodule.mem_dualAnnihilator]
      intro M hM
      obtain ⟨p,rfl⟩ := hM
      change pairForm (tensorVecQ p.val D.n) x y.val = 0
      rw [pair_tensor,dot_swap y.val,show dot D.n y.val = 0 from y.property,mul_zero]⟩

def J (D : Plane h) : V3 →ₗ[ℂ] (D.H →ₗ[ℂ] D.E) where
  toFun x :=
    { toFun := D.product x
      map_add' := by
        intro y z
        apply Subtype.ext
        apply LinearMap.ext
        intro M
        exact map_add (pairForm M.val x) y.val z.val
      map_smul' := by
        intro c y
        apply Subtype.ext
        apply LinearMap.ext
        intro M
        exact map_smul (pairForm M.val x) c y.val }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    apply LinearMap.ext
    intro M
    exact LinearMap.congr_fun (map_add (pairForm M.val) x y) z.val
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    apply LinearMap.ext
    intro M
    exact LinearMap.congr_fun (map_smul (pairForm M.val) c x) z.val

lemma J_at (D : Plane h) (x : V3) (y : D.H) (M : PairSpace h) :
    (D.J x y).val M = pairForm M.val x y.val := rfl

lemma J_regular (D : Plane h) (u : V3) (hu : Function.Surjective (first h u)) :
    Function.Bijective (D.J u) := by
  have hs : Function.Surjective (evalL h u) := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [D.reg.evalL_full hu]
    exact (Module.finrank_fin_fun ℂ).symm
  have hi : Function.Injective (D.J u) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    apply Subtype.ext
    funext i
    obtain ⟨M,hM⟩ := hs (unit3 i)
    have he : dot a.val (evalL h u M) = 0 := LinearMap.congr_fun (congrArg Subtype.val ha) M
    rwa [hM,dot_unit3] at he
  have heq : Module.finrank ℂ D.H = Module.finrank ℂ D.E :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) (D.edim.trans_eq D.hdim.symm)
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hi⟩

end Plane

end

end PU2.PeriodicFive
