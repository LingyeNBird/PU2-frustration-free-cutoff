module

public import PU2.QutritRank3G10OneSideSecantDirection
public import PU2.QutritRank3G10OneSideBinPred

@[expose] public section


/-!
# One successor branch and no predecessor branch

Choose a secant avoiding the finite set of possible long word
starts. The five-site injection and six-site vanishing feed the
height-one tail bound. Together with the other binary charts this
settles the entire one-sided case, in either orientation.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Filter Module QSkew
namespace Secant

variable {E : Axes z} {d b c p q r g s l : ℂ}

lemma axis_eval (E : Axes z) (v : V) (s l : ℂ) :
    ev (axis E s l) v = ev E.y v - (s*ev E.x v + (1+l)*ev z v) := by
  rw [axis,ev_comm,map_sub,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    ev_comm v E.y,ev_comm v E.x,ev_comm v z]

lemma single_miss (E : Axes z) (hv : v ≠ 0) :
    ∀ᶠ s in cofinite, ∀ᶠ l in cofinite, ev (axis E s l) v ≠ 0 := by
  by_cases hz : ev z v = 0
  · have ht : -ev E.x v ≠ 0 ∨ ev E.y v ≠ 0 := by
      by_contra! h₀
      exact hv (physical_eq E ((neg_eq_zero.mp h₀.1).trans (map_zero _).symm)
        (h₀.2.trans (map_zero _).symm) (hz.trans (map_zero _).symm))
    filter_upwards [generic_affine ht] with s hs
    apply Eventually.of_forall
    intro l he
    rw [axis_eval,hz] at he
    apply hs
    linear_combination he
  apply Eventually.of_forall
  intro s
  filter_upwards [generic_affine (a := -ev z v)
    (b := ev E.y v - s*ev E.x v - ev z v) (.inl (neg_ne_zero.mpr hz))] with l hl
  intro he
  rw [axis_eval] at he
  apply hl
  linear_combination he

lemma generic_misses (E : Axes z) (hf : Few (Zone h)) :
    ∀ᶠ s in cofinite, ∀ᶠ l in cofinite, misses h (axis E s l) := by
  obtain ⟨S,hS,hm,he⟩ := finite_reps hf
  have h₀ : ∀ᶠ s in cofinite, ∀ v ∈ S, ∀ᶠ l in cofinite, ev (axis E s l) v ≠ 0 :=
    (eventually_all_finite hS).mpr fun v hv => single_miss E (hm v hv).1
  filter_upwards [h₀] with s hs
  filter_upwards [(eventually_all_finite hS).mpr hs] with l hl v hv hv' hh
  obtain ⟨w,hw,hw'⟩ := he v hv hv'
  obtain ⟨a,rfl⟩ := scalar_of_ray hw'
  exact hl _ hw (by rw [map_smul,hh,smul_zero])

theorem Coeff.dimensions (H : Coeff d b c p q r)
    (D : Laws (gen h E.x) (gen h E.y) (gen h z) d b c p q r)
    (hz : z ≠ 0) (hp : NoPred h) (hf : Few (Zone h)) :
    dim h 5 ≤ 2 ∧ dim h 6 = 0 := by
  obtain ⟨g,hd,hm⟩ := (H.directions.and (H.source_pencil.lift (generic_misses E hf))).exists
  let A := Response.make H.hc H.gap H.hd hd.hu
  obtain ⟨t,⟨i,j,J,he,ht⟩,hh⟩ := ((hd.chords A).and (inv_generic hm)).exists
  exact ⟨(dim_le _ _ _).trans (J.bound D hz),
    (dim_zero_iff h 6).mpr ⟨_,J.six D he hd.hu A ht hp hh⟩⟩

end Secant

theorem Outer.secant {E : Axes z} {d b c p q r : ℂ}
    (D : Outer h z E d b c p q r) (hp : NoPred h) (hb : b ≠ 1) :
    ¬ IsFF1DOpenQ h 14 := by
  have H : Secant.Coeff d b c p q r :=
    ⟨D.c_ne,D.gap,D.delta hp,hb,D.kappa (simple_of_no_pred hp z)⟩
  have A := D.only.sq
  have hi := D.height_one hp hb
  obtain ⟨h₅,h₆⟩ := H.dimensions D.laws A.nz hp (few_zone A hp hi)
  have hg := (Move3.seven A hp h₅).1
  have he := hilb_growth h 5
  simp only [Nat.reduceAdd] at he
  have B : Branch h E.a E.y := ⟨A.base,hp,E.na,E.ny,D.branch_head E.ax E.az⟩
  exact height_one_tail A B E.za hi h₆ (by omega)

theorem one_side (A : Square h z) (hp : NoPred h) (hs : ¬NoSucc h) :
    ¬ IsFF1DOpenQ h 14 := by
  have hh := simple_of_no_pred hp z
  unfold NoSucc at hs
  push Not at hs
  obtain ⟨a,ha,hb⟩ := hs
  obtain ⟨w,E,_,_,he⟩ := normalize_branch (only_if_simple A hh) ha (binary_branch A hh ha hb) hb
  rcases he with ⟨d,b,c,p,q,r,D,hd⟩ | ⟨c,p,q,r,D⟩
  · by_cases h₁ : b = 1
    · subst b
      exact D.b_one hd
    exact D.secant hp h₁
  exact Inner.cutoff D (.inl hp)

theorem one_side_either (A : Square h z) (ha : (NoPred h ∧ ¬NoSucc h) ∨ (NoSucc h ∧ ¬NoPred h)) :
    ¬ IsFF1DOpenQ h 14 := by
  rcases ha with ⟨hp,hs⟩ | ⟨hs,hp⟩
  · exact one_side A hp hs
  exact fun hf => one_side A.reverse ((noPred_rev _).mpr hs) ((noSucc_rev _).not.mpr hp)
    ((isFF1DOpenQ_revOp_iff h 14).mpr hf)


end
end G10
end QR3
end PU2
