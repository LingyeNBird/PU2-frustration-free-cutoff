module

public import PU2.QutritRank4ResidualActions

@[expose] public section


/-!
# Exact six-site cutoff in the presence of an alternating relation

The final quartic obstruction uses two coordinates for a residue modulo
t² − a t − b. Multiplication by t, 1+t and m+nt can be cancelled by
elementary linear algebra when the respective factors are nonzero on
the roots. This is valid also for a double root. The two exceptional
models used below have explicit two-by-two representations.

The resulting upper theorem has no positivity hypothesis. The exact
lower example is the positive semidefinite four-row Gram interaction
with relations xy−yx, xx, zx−yy, zz−yz.
-/

namespace PU2
namespace QSkew
open QBranch QBoundary
open scoped Matrix BigOperators ComplexOrder
noncomputable section

variable {h : TwoQuditOp 3} {e : Frame} {a b m n : ℂ}

/-- Multiplication by m + n t in the basis 1,t. -/
def times (a b m n : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (m*p.1+b*n*p.2, n*p.1+(m+a*n)*p.2)

def UnitAt (a b m n : ℂ) : Prop :=
  ∀ t : ℂ, t^2 = a*t+b → m+n*t ≠ 0

lemma UnitAt.det (H : UnitAt a b m n) : m*(m+a*n)-b*n^2 ≠ 0 := by
  intro he
  by_cases hn : n = 0
  · subst n
    obtain ⟨t,ht⟩ := root_monic a b
    have hm : m ≠ 0 := by simpa using H t ht
    simp [hm] at he
  apply H (-m/n)
  · field_simp
    linear_combination he
  · field_simp
    ring

lemma UnitAt.cancel (H : UnitAt a b m n) {p : ℂ × ℂ}
    (he : times a b m n p = (0,0)) : p = (0,0) := by
  obtain ⟨u,v⟩ := p
  obtain ⟨h₁,h₂⟩ : m*u+b*n*v = 0 ∧ n*u+(m+a*n)*v = 0 := Prod.mk.inj he
  apply Prod.ext
  · change u = 0
    apply mul_left_cancel₀ H.det
    linear_combination (m+a*n)*h₁ - b*n*h₂
  · change v = 0
    apply mul_left_cancel₀ H.det
    linear_combination m*h₂ - n*h₁

/-- Pair two consecutive coordinates and take a minor over the binary
quadratic quotient. -/
def minorPair (a b : ℂ) (u v : Qudit 6) (i i' j j' : Fin 6) : ℂ × ℂ :=
  (u i*v j - u j*v i + b*(u i'*v j' - u j'*v i'),
   u i*v j' - u j'*v i + (u i'*v j-u j*v i') + a*(u i'*v j' - u j'*v i'))

lemma AllMinors.pair (H : AllMinors a b m n) (i i' j j' : Fin 6) :
    minorPair a b (mixedRow a b m n) (squareRow a b m n) i i' j j' = (0,0) := by
  rw [minorPair,H i j,H i' j',H i j',H i' j]
  simp

lemma AllMinors.at_zero (H : AllMinors a b m n) (hb : b = 0) : m = 0 := by
  have he := H 0 2
  subst b
  simp [mixedRow,squareRow] at he
  exact he

set_option maxHeartbeats 1800000 in
lemma minor_factor (a b m n : ℂ) :
    minorPair a b (mixedRow a b m n) (squareRow a b m n) 4 5 0 1 =
      times a b (-n) 0 (times a b 0 1 (times a b 0 1 (times a b m n (times a b m n
        (times a b 1 1 (-(n*(b+1)),m)))))) := by
  apply Prod.ext <;> simp [minorPair,mixedRow,squareRow,times] <;> ring

lemma minor_constant (a b m : ℂ) :
    minorPair a b (mixedRow a b m 0) (squareRow a b m 0) 2 3 4 5 =
      times a b 0 1 (times a b 0 1 (times a b 1 1 (-m^3,0))) := by
  apply Prod.ext <;> simp [minorPair,mixedRow,squareRow,times] <;> ring

abbrev Rest (h : TwoQuditOp 3) (e : Frame) (a b m n : ℂ) :=
  MonoTable h e a b 0 1 0 0 m n 0 0

lemma unit_f (D : Rest h e a b m n) : UnitAt a b m n := by
  intro t ht hz
  apply scalar_monic D (z := 0) ht
  · rw [hz]
    ring
  · ring

lemma unit_succ (D : Rest h e a b m n) : UnitAt a b 1 1 := by
  intro t ht hz
  have hh : t = -1 := by linear_combination hz
  subst t
  exact Table.no_neg_one D ht

lemma unit_var (D : Rest h e a b m n) (H : AllMinors a b m n) : UnitAt a b 0 1 := by
  intro t ht hz
  have hh : t = 0 := by linear_combination hz
  subst t
  have hb : b = 0 := by linear_combination -ht
  exact unit_f D 0 ht (by rw [AllMinors.at_zero H hb]; ring)

lemma no_constant (D : Rest h e a b m 0) (H : AllMinors a b m 0) : False := by
  have he := H.pair 2 3 4 5
  rw [minor_constant] at he
  have hu := unit_var D H
  have hh := (unit_succ D).cancel (hu.cancel (hu.cancel he))
  have hm : m = 0 := by
    have hz : -m^3 = 0 := (Prod.mk.inj hh).1
    by_contra hn
    exact neg_ne_zero.mpr (pow_ne_zero _ hn) hz
  obtain ⟨t,ht⟩ := root_monic a b
  exact unit_f D t ht (by simp [hm])

lemma no_linear (D : Rest h e a b m n) (H : AllMinors a b m n) (hn : n ≠ 0) : False := by
  have he := H.pair 4 5 0 1
  rw [minor_factor] at he
  have hc : UnitAt a b (-n) 0 := fun _ _ => by simp [hn]
  have hu := unit_var D H
  have hf := unit_f D
  have hh := (unit_succ D).cancel (hf.cancel (hf.cancel (hu.cancel (hu.cancel (hc.cancel he)))))
  obtain ⟨hb,hm⟩ := Prod.mk.inj hh
  have he' : b = -1 := by
    have ht := (mul_eq_zero.mp (neg_eq_zero.mp hb)).resolve_left hn
    exact eq_neg_of_add_eq_zero_left ht
  subst m b
  exact no_reciprocal_model D

theorem no_residual : ¬ ResidualCase := by
  rintro ⟨h,e,a,b,m,n,H,D⟩
  have hm := residual_minors D H
  by_cases hn : n = 0
  · subst n
    exact no_constant D hm
  exact no_linear D hm hn

theorem no_regular : ¬ RegularCase := fun hr => no_residual (regular_residual hr)

theorem no_bad (B : Bad h e) : False := no_regular B.regular

end
end QSkew

open scoped ComplexOrder

/-- Rank four and a nonzero alternating relation give a universal
six-site test for open qutrit chains. -/
theorem qutrit_rank_four_skew_cutoff_six (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hs : ∃ r ∈ rowSpaceQ h, r ≠ 0 ∧ ∀ i j, r (i,j) = -r (j,i))
    (hf : IsFF1DOpenQ h 6) : ∀ L, IsFF1DOpenQ h L := by
  obtain ⟨e,hc⟩ := QSkew.commuting_frame hs
  by_contra hn
  exact QSkew.no_bad (h := h) (e := e) ⟨hk,hc,hn,hf⟩

theorem qutrit_rank_four_skew_1d_open_lower_six :
    ∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (opKerQ h) = 5 ∧
      (∃ r ∈ rowSpaceQ h, r ≠ 0 ∧ ∀ i j, r (i,j) = -r (j,i)) ∧
      IsFF1DOpenQ h 5 ∧ ¬ IsFF1DOpenQ h 6 :=
  ⟨_,QCert.Skew.example_six⟩

theorem qutrit_rank_four_skew_1d_open_cutoff_exact :
    (∀ h : TwoQuditOp 3, Module.finrank ℂ (opKerQ h) = 5 →
      (∃ r ∈ rowSpaceQ h, r ≠ 0 ∧ ∀ i j, r (i,j) = -r (j,i)) →
      IsFF1DOpenQ h 6 → ∀ L, IsFF1DOpenQ h L) ∧
    (∃ h : TwoQuditOp 3, h.PosSemidef ∧ Module.finrank ℂ (opKerQ h) = 5 ∧
      (∃ r ∈ rowSpaceQ h, r ≠ 0 ∧ ∀ i j, r (i,j) = -r (j,i)) ∧
      IsFF1DOpenQ h 5 ∧ ¬ IsFF1DOpenQ h 6) :=
  ⟨qutrit_rank_four_skew_cutoff_six,qutrit_rank_four_skew_1d_open_lower_six⟩

theorem qutrit_rank_four_skew_1d_open_least :
    IsLeast {n : ℕ | ∀ h : TwoQuditOp 3, Module.finrank ℂ (opKerQ h) = 5 →
      (∃ r ∈ rowSpaceQ h, r ≠ 0 ∧ ∀ i j, r (i,j) = -r (j,i)) →
      IsFF1DOpenQ h n → ∀ L, IsFF1DOpenQ h L} 6 := by
  refine ⟨qutrit_rank_four_skew_cutoff_six,?_⟩
  intro n hn
  obtain ⟨h,_,hk,hs,h₅,h₆⟩ := qutrit_rank_four_skew_1d_open_lower_six
  by_contra! hlt
  exact h₆ (hn h hk hs (isFF1DOpenQ_mono (by omega) h₅) _)

theorem qutrit_rank_four_skew_1d_open_least_psd :
    IsLeast {n : ℕ | ∀ h : TwoQuditOp 3, h.PosSemidef →
      Module.finrank ℂ (opKerQ h) = 5 →
      (∃ r ∈ rowSpaceQ h, r ≠ 0 ∧ ∀ i j, r (i,j) = -r (j,i)) →
      IsFF1DOpenQ h n → ∀ L, IsFF1DOpenQ h L} 6 := by
  refine ⟨fun h _ => qutrit_rank_four_skew_cutoff_six h,?_⟩
  intro n hn
  obtain ⟨h,hp,hk,hs,h₅,h₆⟩ := qutrit_rank_four_skew_1d_open_lower_six
  by_contra! hlt
  exact h₆ (hn h hp hk hs (isFF1DOpenQ_mono (by omega) h₅) _)

theorem qutrit_rank_four_skew_quadAlg_cutoff (h : TwoQuditOp 3)
    (hk : Module.finrank ℂ (opKerQ h) = 5)
    (hs : ∃ r ∈ rowSpaceQ h, r ≠ 0 ∧ ∀ i j, r (i,j) = -r (j,i)) :
    0 < Module.finrank ℂ (QuadAlg (rowSpaceQ h) 6) ↔
      ∀ L, 0 < Module.finrank ℂ (QuadAlg (rowSpaceQ h) L) := by
  simp only [← isFF1DOpenQ_iff_finrank_quadAlg_pos]
  exact ⟨qutrit_rank_four_skew_cutoff_six h hk hs,fun he => he 6⟩

end PU2
