module

public import PU2.QutritRank3TailBounds
public import PU2.BosonicUpper
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section


/-!
# Ternary forms for elementary path bounds

The only result used from the existing bosonic dimension calculation
is the monomial count. Extracting the top degrees of a product gives
a homogeneous common divisor whenever two nonzero forms fail to be
relatively prime. This suffices for the small-degree intersection tests.
-/

namespace PU2
namespace QR3
namespace Forms
open MvPolynomial QBoundary QBranch
open scoped BigOperators Matrix
noncomputable section

abbrev Pol := MvPolynomial (Fin 3) ℂ
abbrev Space (n : ℕ) := homogeneousSubmodule (Fin 3) ℂ n

local instance space_finite (n : ℕ) : FiniteDimensional ℂ (Space n) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)

private lemma coefficient_sum (N d n : ℕ) (hn : n ≤ N) :
    (koszulPoly N 0 (d+1)).coeff n =
    ∑ i ∈ Finset.range (n+1), (koszulPoly N 0 d).coeff i := by
  let B := ∑ j ∈ Finset.range (N+1), (Polynomial.X : Polynomial ℕ)^j
  have hB (k : ℕ) (hk : k ≤ N) : B.coeff k = 1 := by
    change Polynomial.lcoeff ℕ k B = 1
    unfold B
    rw [map_sum]
    simp [Polynomial.lcoeff_apply,Polynomial.coeff_X_pow,Finset.mem_range.mpr (by omega : k < N+1)]
  have he (j : ℕ) : koszulPoly N 0 j = B^j := by simp [koszulPoly,B]
  rw [he,pow_succ,Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i k => (B^d).coeff i * B.coeff k)]
  exact Finset.sum_congr rfl fun i _ => by rw [hB _ (by omega),mul_one,he]

private lemma rank_sum (d n : ℕ) :
    Module.finrank ℂ (homogeneousSubmodule (Fin (d+1)) ℂ n) =
      ∑ i ∈ Finset.range (n+1), Module.finrank ℂ (homogeneousSubmodule (Fin d) ℂ i) := by
  rw [finrank_homogeneousSubmodule_eq_koszulPoly _ n n le_rfl,coefficient_sum _ _ _ le_rfl]
  apply Finset.sum_congr rfl
  intro i hi
  exact (finrank_homogeneousSubmodule_eq_koszulPoly d n i
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).symm

lemma rank_one (n : ℕ) : Module.finrank ℂ (homogeneousSubmodule (Fin 1) ℂ n) = 1 := by
  rw [finrank_homogeneousSubmodule_eq_koszulPoly _ n n le_rfl]
  simp only [koszulPoly,pow_one,pow_zero,one_mul]
  change Polynomial.lcoeff ℕ n _ = 1
  rw [map_sum]
  simp [Polynomial.lcoeff_apply,Polynomial.coeff_X_pow]

lemma rank_two (n : ℕ) : Module.finrank ℂ (homogeneousSubmodule (Fin 2) ℂ n) = n+1 := by
  rw [rank_sum 1]
  simp [rank_one]

theorem dimension (n : ℕ) : 2 * Module.finrank ℂ (Space n) = (n+1)*(n+2) := by
  have he (k : ℕ) : Module.finrank ℂ (Space k) = ∑ i ∈ Finset.range (k+1), (i+1) := by
    rw [rank_sum 2]
    simp only [rank_two]
  rw [he]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih]
    ring

lemma dimension_one : Module.finrank ℂ (Space 1) = 3 := by
  have he := dimension 1
  omega

lemma dimension_nine : Module.finrank ℂ (Space 9) = 55 := by
  have he := dimension 9
  omega

variable {n m k : ℕ} {f g p q : Pol}

/-- Top homogeneous part. -/
def high (f : Pol) := homogeneousComponent f.totalDegree f

lemma high_degree (f : Pol) : (high f).IsHomogeneous f.totalDegree :=
  homogeneousComponent_isHomogeneous _ _

lemma high_eq (hf : f.IsHomogeneous n) (hn : f ≠ 0) : high f = f := by
  rw [high,hf.totalDegree hn,homogeneousComponent_eq_self hf]

lemma top_component (f g : Pol) :
    homogeneousComponent (f.totalDegree+g.totalDegree) (f*g) = high f * high g := by
  let a := f.totalDegree
  let b := g.totalDegree
  let F := fun i => homogeneousComponent i f
  let G := fun j => homogeneousComponent j g
  let L := homogeneousComponent (a+b) (σ := Fin 3) (R := ℂ)
  have hf : ∑ i ∈ Finset.range (a+1), F i = f := sum_homogeneousComponent _
  have hg : ∑ j ∈ Finset.range (b+1), G j = g := sum_homogeneousComponent _
  have hh (i j : ℕ) : L (F i * G j) = if a+b = i+j then F i * G j else 0 :=
    homogeneousComponent_of_mem (m := a+b) (n := i+j)
      ((homogeneousComponent_isHomogeneous i f).mul (homogeneousComponent_isHomogeneous j g))
  change L (f*g) = F a * G b
  calc
    _ = L ((∑ i ∈ Finset.range (a+1), F i) * (∑ j ∈ Finset.range (b+1), G j)) :=
      by rw [hf,hg]
    _ = F a * G b := by
      simp only [Finset.sum_mul,Finset.mul_sum,map_sum,hh]
      rw [Finset.sum_comm,Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr (show a < a+1 by omega))]
      · simp
      · intro i hi hne
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_range] at hi hj
        exact ite_eq_right (by omega)

theorem high_product (hf : f ≠ 0) (hg : g ≠ 0) : high (f*g) = high f * high g := by
  rw [high,totalDegree_mul_of_isDomain hf hg,top_component]

lemma constant (hf : f.IsHomogeneous 0) (hn : f ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ f = C c := by
  have he := totalDegree_eq_zero_iff_eq_C.mp (hf.totalDegree hn)
  exact ⟨_,fun h₀ => hn (he.trans (by rw [h₀,map_zero])),he⟩

lemma nonunit_pos (hf : f ≠ 0) (hu : ¬ IsUnit f) : 1 ≤ f.totalDegree := by
  by_contra! hlt
  have he := totalDegree_eq_zero_iff_eq_C.mp (by omega : f.totalDegree = 0)
  have hn : f.coeff 0 ≠ 0 := fun h₀ => hf (he.trans (by rw [h₀,map_zero]))
  exact hu (he.symm ▸ (isUnit_iff_ne_zero.mpr hn).map C)

/-- Keep only the required homogeneous degree in a quotient. -/
theorem homogeneous_quotient (hf : f.IsHomogeneous m) (hn : f ≠ 0)
    (hg : g.IsHomogeneous (m+n)) (hd : f ∣ g) :
    ∃ r : Pol, r.IsHomogeneous n ∧ g = f * r := by
  by_cases he : g = 0
  · exact ⟨0,isHomogeneous_zero _ _ _,by rw [he,mul_zero]⟩
  obtain ⟨r,rfl⟩ := hd
  have hr : r ≠ 0 := fun h₀ => he (by rw [h₀,mul_zero])
  have hh := hg.totalDegree he
  rw [totalDegree_mul_of_isDomain hn hr,hf.totalDegree hn] at hh
  refine ⟨high r,by rw [← Nat.add_left_cancel hh]; exact high_degree _,?_⟩
  exact (high_eq hg he).symm.trans ((high_product hn hr).trans (by rw [high_eq hf hn]))

/-- Replace a possibly inhomogeneous common factor by its highest part. -/
theorem split_common (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous m)
    (fnz : f ≠ 0) (gnz : g ≠ 0) (hc : ¬ IsRelPrime f g) :
    ∃ (k : ℕ) (p a b : Pol), 1 ≤ k ∧ k ≤ n ∧ k ≤ m ∧
      p.IsHomogeneous k ∧ a.IsHomogeneous (n-k) ∧ b.IsHomogeneous (m-k) ∧
      p ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ f = p*a ∧ g = p*b := by
  unfold IsRelPrime at hc
  push Not at hc
  obtain ⟨p,⟨a,rfl⟩,⟨b,rfl⟩,hu⟩ := hc
  have hp : p ≠ 0 := fun he => fnz (by rw [he,zero_mul])
  have ha : a ≠ 0 := fun he => fnz (by rw [he,mul_zero])
  have hb : b ≠ 0 := fun he => gnz (by rw [he,mul_zero])
  have ef := (high_eq hf fnz).symm.trans (high_product hp ha)
  have eg := (high_eq hg gnz).symm.trans (high_product hp hb)
  have h₁ := hf.totalDegree fnz
  have h₂ := hg.totalDegree gnz
  rw [totalDegree_mul_of_isDomain hp ha] at h₁
  rw [totalDegree_mul_of_isDomain hp hb] at h₂
  refine ⟨_,_,_,_,nonunit_pos hp hu,by omega,by omega,high_degree p,?_,?_,
    fun he => fnz (by rw [ef,he,zero_mul]),fun he => fnz (by rw [ef,he,mul_zero]),
    fun he => gnz (by rw [eg,he,mul_zero]),ef,eg⟩
  · rw [← h₁,Nat.add_sub_cancel_left]
    exact high_degree _
  · rw [← h₂,Nat.add_sub_cancel_left]
    exact high_degree _


def lin (z : V) : Pol := ∑ i, C (z i) * X i

lemma lin_degree (z : V) : (lin z).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)

lemma eval_lin (z x : V) : eval x (lin z) = ev z x := by
  simp [lin,ev_apply]

lemma lin_ne {z : V} (hz : z ≠ 0) : lin z ≠ 0 := by
  obtain ⟨x,hx⟩ := ev_surjective hz 1
  intro he
  rw [← eval_lin,he,map_zero] at hx
  exact zero_ne_one hx

def linearForm : V →ₗ[ℂ] Space 1 where
  toFun z := ⟨lin z,lin_degree z⟩
  map_add' x y := Subtype.ext (by
    change lin (x+y) = lin x + lin y
    simp [lin,add_mul,Finset.sum_add_distrib])
  map_smul' c x := Subtype.ext (by
    change lin (c • x) = c • lin x
    simp [lin,smul_eq_C_mul,Finset.mul_sum,mul_assoc])

lemma linear_inj : Function.Injective linearForm := by
  rw [injective_iff_map_eq_zero]
  intro z he
  by_contra hz
  exact lin_ne hz (congrArg Subtype.val he)

lemma linear_onto : Function.Surjective linearForm := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [LinearMap.finrank_range_of_inj linear_inj,Module.finrank_fin_fun,dimension_one]

theorem linear_repr (hf : f.IsHomogeneous 1) (hn : f ≠ 0) : ∃ z : V, z ≠ 0 ∧ f = lin z := by
  obtain ⟨z,hz⟩ := linear_onto ⟨f,hf⟩
  have he : f = lin z := (congrArg Subtype.val hz).symm
  exact ⟨z,fun h₀ => hn (by rw [he,h₀]; simp [lin]),he⟩

lemma ray_vanish (hf : f.IsHomogeneous n) {u v : V} (he : ray u = ray v) (hu : eval u f = 0) :
    eval v f = 0 := by
  obtain ⟨c,rfl⟩ := scalar_of_ray he
  rw [hf.eval_smul,hu,mul_zero]

end
end Forms
end QR3
end PU2
