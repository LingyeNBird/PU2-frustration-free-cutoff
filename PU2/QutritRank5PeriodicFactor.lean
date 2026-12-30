module

public import PU2.QutritRank5PeriodicPencil
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

@[expose] public section


/-!
# Linear relations forced by a cubic obstruction

Over the polynomial ring a rank-one matrix is a product of two polynomial
vectors. Dividing by a column gcd avoids rational functions. Only total degree
is needed, since the annihilator equations remove any constant terms.
-/
namespace PU2.PeriodicFive

noncomputable section

abbrev I3 := Fin 3
abbrev II := I3 × I3
abbrev V3 := Qudit 3
abbrev MP := MvPolynomial I3 ℂ

/-- Factor a rank-one array without passing to a field of fractions. -/
lemma rank_one_factor {α β R : Type} [CommRing R] [IsDomain R] [NormalizedGCDMonoid R]
    [Fintype α] (d : α → β → R) (a : α) (b : β) (hab : d a b ≠ 0)
    (h : ∀ i j, d a b * d i j = d i b * d a j) :
    ∃ u : α → R, ∃ v : β → R, ∀ i j, d i j = u i * v j := by
  classical
  let col := fun i => d i b
  let g := Finset.univ.gcd col
  have hg : g ≠ 0 :=
    Finset.gcd_ne_zero_iff.mpr ⟨a, Finset.mem_univ _, hab⟩
  have hc (i) : g ∣ d i b := Finset.gcd_dvd (Finset.mem_univ i)
  choose u hu using hc
  have ha : u a ≠ 0 := right_ne_zero_of_mul (by rwa [← hu a])
  have hv (j) : u a ∣ d a j := by
    have hd : d a b ∣ Finset.univ.gcd (fun i => col i * d a j) := by
      apply Finset.dvd_gcd
      intro i _
      exact ⟨d i j,(h i j).symm⟩
    have he : d a b ∣ g * d a j :=
      dvd_trans hd (Finset.gcd_mul_right' Finset.univ col (d a j)).dvd
    rw [hu a] at he
    exact (mul_dvd_mul_iff_left hg).mp he
  choose v hv' using hv
  refine ⟨u,v,fun i j => ?_⟩
  apply mul_left_cancel₀ hab
  rw [h i j, hu a, hu i, hv' j]
  ring

open MvPolynomial

def ev (f : II → MP) (z : V3) : TwoQudit 3 := fun ij => eval z (f ij)

def leftKill (z : V3) (w : TwoQudit 3) : Prop :=
  ∀ j : I3, ∑ i, z i * w (i,j) = 0

/-- A left relation on the physical kernel. -/
def HasLinear (h : TwoQuditOp 3) : Prop :=
  ∃ l : V3 →ₗ[ℂ] TwoQudit 3, l ≠ 0 ∧ ∀ z, l z ∈ opKerQ h ∧ leftKill z (l z)

def Good (h : TwoQuditOp 3) (p : II → MP) : Prop :=
  ∀ z, ev p z ∈ opKerQ h ∧ leftKill z (ev p z)

lemma cancel_eval {a b : MP} (ha : a ≠ 0) (he : ∀ z, eval z a * eval z b = 0)
    (z : V3) : eval z b = 0 := by
  have hab : a*b = 0 := by
    apply MvPolynomial.funext
    intro w
    rw [map_mul, map_zero, he]
  rw [(mul_eq_zero.mp hab).resolve_left ha,map_zero]

lemma Good.cancel {h : TwoQuditOp 3} {a : MP} {p : II → MP} (ha : a ≠ 0)
    (hp : Good h (fun i => a*p i)) : Good h p := by
  intro z
  constructor
  · rw [mem_opKerQ_iff_forall_rowSpaceQ]
    intro r hr
    let b := ∑ i, C (r i) * p i
    have hb (x : V3) : eval x b = r ⬝ᵥ ev p x := by
      simp [b, dotProduct, ev]
    rw [← hb]
    refine cancel_eval ha (fun x => ?_) z
    rw [hb]
    have hx := (mem_opKerQ_iff_forall_rowSpaceQ h _).mp (hp x).1 r hr
    simp only [dotProduct, ev, map_mul, Finset.mul_sum] at hx ⊢
    rw [← hx]
    exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)
  · intro j
    let b : MP := ∑ i, X i * p (i,j)
    have hb (x : V3) : eval x b = ∑ i, x i * ev p x (i,j) := by
      simp [b, ev]
    rw [← hb]
    refine cancel_eval ha (fun x => ?_) z
    rw [hb]
    have hx := (hp x).2 j
    simp only [ev, map_mul, Finset.mul_sum] at hx ⊢
    rw [← hx]
    exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)

lemma nonzero_eval {p : MP} (hp : p ≠ 0) : ∃ z : V3, eval z p ≠ 0 := by
  by_contra! h
  exact hp (MvPolynomial.funext fun z => by rw [h z,map_zero])

private lemma tiny {d : I3 →₀ ℕ} (ht : ∑ i, d i ≤ 1) :
    d = 0 ∨ ∃ i : I3, d = Finsupp.single i 1 := by
  rw [Fin.sum_univ_three] at ht
  by_cases h0 : d 0 = 0
  · by_cases h1 : d 1 = 0
    · by_cases h2 : d 2 = 0
      · left; ext i; fin_cases i <;> simp [h0,h1,h2]
      · right; refine ⟨2,?_⟩; ext i; fin_cases i <;>
          norm_num [Finsupp.single_apply] <;> omega
    · right; refine ⟨1,?_⟩; ext i; fin_cases i <;>
        norm_num [Finsupp.single_apply] <;> omega
  · right; refine ⟨0,?_⟩; ext i; fin_cases i <;>
      norm_num [Finsupp.single_apply] <;> omega

lemma affine_eval {p : MP} (hp : p.totalDegree ≤ 1) (z w : V3) (c : ℂ) :
    eval (z+c•w) p = eval z p + c*(eval w p - eval (0 : V3) p) := by
  have h (d) (hd : d ∈ p.support) : d = 0 ∨ ∃ i : I3, d = Finsupp.single i 1 := by
    apply tiny
    have hh := (le_totalDegree hd).trans hp
    simp only [Finsupp.sum] at hh
    rw [← Finset.sum_subset (Finset.subset_univ d.support)
      (fun i _ hi => Finsupp.notMem_support_iff.mp hi)]
    exact hh
  rw [p.as_sum]
  simp only [map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  rcases h d hd with rfl|⟨i,rfl⟩
  · simp
  · have hr (x : ℂ) : monomial (Finsupp.single i 1) x = C x * (X i : MP) := by
      rw [X,C_mul_monomial,mul_one]
    rw [hr]
    simp
    ring

lemma Good.origin {h : TwoQuditOp 3} {p : II → MP} (hp : Good h p)
    (ht : ∀ i, (p i).totalDegree ≤ 1) (ij : II) : ev p 0 ij = 0 := by
  rcases ij with ⟨i,j⟩
  let z : V3 := Pi.single i 1
  have ha := (hp z).2 j
  have hb := (hp (-z)).2 j
  have h1 : eval z (p (i,j)) = 0 := by simpa [ev,z,Pi.single_apply] using ha
  have h2 : eval (-z) (p (i,j)) = 0 := by simpa [ev,z,Pi.single_apply] using hb
  have he := affine_eval (ht (i,j)) 0 z (-1)
  rw [neg_one_smul, zero_add,h1,h2] at he
  unfold ev
  linear_combination -he / 2

theorem Good.to_linear {h : TwoQuditOp 3} {p : II → MP} (hp : Good h p)
    (ht : ∀ i, (p i).totalDegree ≤ 1) (a : II) (ha : p a ≠ 0) : HasLinear h := by
  have he (z w : V3) (c : ℂ) (i : II) :
      ev p (z+c•w) i = ev p z i + c * ev p w i := by
    have hz := hp.origin ht i
    unfold ev at *
    rw [affine_eval (ht i), hz, sub_zero]
  let l : V3 →ₗ[ℂ] TwoQudit 3 :=
    { toFun := ev p
      map_add' := by
        intro x y
        funext i
        simpa using he x y 1 i
      map_smul' := by
        intro c w
        funext i
        simpa [hp.origin ht i] using he 0 w c i }
  refine ⟨l, ?_,hp⟩
  obtain ⟨z,hz⟩ := nonzero_eval ha
  exact fun h0 => hz (congrFun (LinearMap.congr_fun h0 z) a)

def minorLaw (d : II → II → MP) : Prop :=
  ∀ a b i j, d a b * d i j = d i b * d a j

/-- The first index is read in physical order and the second index in
reversed order. This makes both invariants left-annihilator equations. -/
theorem cubic_factor_choice (h h' : TwoQuditOp 3) (d : II → II → MP)
    (hl : ∀ j, Good h (fun i => d i j)) (hr : ∀ i, Good h' (d i))
    (hm : minorLaw d) (hd : ∀ i j, (d i j).totalDegree ≤ 3)
    (a b : II) (hab : d a b ≠ 0) : HasLinear h ∨ HasLinear h' := by
  classical
  let : NormalizationMonoid MP := Classical.choice (inferInstance : Nonempty (NormalizationMonoid MP))
  let := UniqueFactorizationMonoid.toNormalizedGCDMonoid MP
  obtain ⟨u,v,he⟩ := rank_one_factor d a b hab (hm a b)
  have hne : u a * v b ≠ 0 := by rwa [← he]
  have ha := left_ne_zero_of_mul hne
  have hb := right_ne_zero_of_mul hne
  have hu : Good h u := by
    apply Good.cancel hb
    simp_rw [mul_comm (v b), ← he]
    exact hl b
  have hv : Good h' v := by
    apply Good.cancel ha
    simp_rw [← he]
    exact hr a
  by_cases small : ∀ i, (u i).totalDegree ≤ 1
  · exact Or.inl (hu.to_linear small a ha)
  · push Not at small
    obtain ⟨i,hi⟩ := small
    have hi0 : u i ≠ 0 := by intro ez; simp [ez] at hi
    right
    apply hv.to_linear _ b hb
    intro j
    by_cases hj : v j = 0
    · simp [hj]
    have hc := hd i j
    rw [he, totalDegree_mul_of_isDomain hi0 hj] at hc
    omega

end

end PU2.PeriodicFive
