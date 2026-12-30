module

public import PU2.QutritRank3G10BothKernelsBound
public import PU2.QutritRank3G10BothSecantPaths

@[expose] public section


/-!
# A fixed plane through the incoming ray prevents a jump

This is the fixed-pencil argument in the primal spaces. All good
first cuts have the same range if a cut through the incoming ray
is injective on the other end one degree later. The range contains
all first contractions by polynomial openness. One degree earlier
injectivity at the specified end then contradicts generation.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module
namespace Twin
variable {E : Axes z} {a b c p q r i j g s l : ℂ}

variable {v₀ e : V}

def Sole (h : TwoQuditOp 3) (a : V) := ∀ x, x ≠ 0 → Branches h x → ray x = ray a

lemma Chart.sole (D : Chart h z E b c p q) : Sole h E.a := fun _ => D.unique_branch

lemma Chart.sole_back (D : Chart h z E b c p q) : Sole (revOp h) E.b := by
  intro x hx hh
  rw [Branches,succ_rev] at hh
  exact D.unique_pred hx hh

lemma right_to_left {Φ : GS h n} :
    mirror h n Φ ∈ LinearMap.range (rightCut (revOp h) n x) ↔
      Φ ∈ LinearMap.range (cut h n x) := by
  constructor
  · rintro ⟨Ψ,hΨ⟩
    obtain ⟨A,rfl⟩ := (mirror h _).surjective Ψ
    exact ⟨A,(mirror h _).injective ((mirror_head _ _).trans hΨ)⟩
  rintro ⟨A,rfl⟩
  exact ⟨_,(mirror_head A x).symm⟩

/-- The reversed transition with input the projection of the mirror. -/
lemma eval_mirror (Φ : GS h (n+1)) (r l : V) :
    (rho (revOp h) r n).eval l (project (revOp h) (n+1) r (mirror h (n+1) Φ)) =
    project (revOp h) n r (mirror h n (cut h n l Φ)) := by
  rw [eval_project,mirror_head]

lemma cut_lift {l : V} (hn : 2 ≤ n) (hl : D h n l = ⊥)
    {Φ : GS h (n+1)} (he : ∀ r, rightCut h n r Φ ∈ LinearMap.range (cut h n l)) :
    Φ ∈ LinearMap.range (cut h (n+1) l) := by
  rw [← project_zero]
  apply steps_detect (by omega) hl
  intro i
  rw [step_project,project_zero,← tail_at,tail_val]
  exact he _

lemma right_lift {r : V} (hn : 2 ≤ n) (hr : D (revOp h) n r = ⊥)
    {Φ : GS h (n+1)} (he : ∀ l, cut h n l Φ ∈ LinearMap.range (rightCut h n r)) :
    Φ ∈ LinearMap.range (rightCut h (n+1) r) := by
  apply mirror_range.mp
  apply cut_lift hn hr
  intro l
  rw [← mirror_head,mirror_range]
  exact he _

lemma miss_step (hn : 2 ≤ n) (hl : D h n x = ⊥) (hd : diff h (n+1) = 1) :
    ∃ Φ : GS h (n+1), Φ ∉ LinearMap.range (cut h (n+1) x) := by
  obtain ⟨u,hu,_⟩ := one_row hn hl hd
  obtain ⟨Φ,rfl⟩ := project_surj _ _ _ u
  exact ⟨Φ,fun hm => hu ((project_zero _ _ _ _).mpr hm)⟩

lemma miss_last (hn : 2 ≤ n) (hr : D (revOp h) n x = ⊥) (hd : diff h (n+1) = 1) :
    ∃ Φ : GS h (n+1), Φ ∉ LinearMap.range (rightCut h (n+1) x) := by
  obtain ⟨Φ,hΦ⟩ := miss_step hn hr ((diff_reverse _ _).trans hd)
  obtain ⟨Ψ,rfl⟩ := (mirror h _).surjective Φ
  exact ⟨Ψ,fun hm => hΦ (mirror_range.mpr hm)⟩

lemma miss_first_slice (hn : 2 ≤ n) (hr : D (revOp h) n x = ⊥) (hd : diff h (n+1) = 1) :
    ∃ Φ : GS h (n+1), ∃ u, cut h n u Φ ∉ LinearMap.range (rightCut h n x) := by
  obtain ⟨Φ,hΦ⟩ := miss_last hn hr hd
  by_contra! he
  exact hΦ (right_lift hn hr (he Φ))

namespace Sole
variable {a : V} (S : Sole h a)
include S

lemma exposure (hn : 2 ≤ n) (hl : D h n x = ⊥) (J : Jump h (n+1))
    (f : Dual ℂ (QBoundary.W h n x)) (u : QBoundary.W h (n+1) x) :
    expose h n x f u ∈ ray a := by
  by_cases he : expose h n x f u = 0
  · rw [he]
    exact Submodule.zero_mem _
  have hh : Branches h (expose h n x f u) := J.2.trans (one_rank hn hl J.1 f u)
  rw [← S _ he hh]
  exact Submodule.mem_span_singleton_self _

lemma when_killed (hn : 2 ≤ n) (hl : D h n x = ⊥) (J : Jump h (n+1))
    (he : ev y a = 0) (u : QBoundary.W h (n+1) x) :
    (rho h x n).eval y u = 0 := by
  by_contra ht
  obtain ⟨f,hf⟩ := functional_ne ht
  rw [Band.col_eval] at hf
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (S.exposure hn hl J f u)
  apply hf
  change ev y (expose h n x f u) = 0
  rw [← hk,map_smul,he,smul_zero]

lemma in_range (hn : 2 ≤ n) (hl : D h n x = ⊥) (J : Jump h (n+1))
    (he : ev y a = 0) :
    LinearMap.range (rightCut h n y) ≤ LinearMap.range (cut h n x) := by
  rintro _ ⟨Φ,rfl⟩
  rw [← project_zero,← eval_project]
  exact S.when_killed hn hl J he _

omit S in
lemma reverse_range (S' : Sole (revOp h) e) (hn : 2 ≤ n) (hr : D (revOp h) n y = ⊥)
    (J : Jump h (n+1)) (he : ev x e = 0) :
    LinearMap.range (cut h n x) ≤ LinearMap.range (rightCut h n y) := by
  rintro _ ⟨Φ,rfl⟩
  rw [← mirror_range,mirror_head]
  exact S'.in_range hn hr ((jump_reverse _ _).mpr J) he (LinearMap.mem_range_self _ _)

lemma same_left (hn : 2 ≤ n) (hl : D h n x = ⊥) (J : Jump h (n+1))
    (he : ev y a = 0) (hi : Function.Injective (rightCut h n y)) :
    LinearMap.range (rightCut h n y) = LinearMap.range (cut h n x) := by
  apply Submodule.eq_of_le_of_finrank_eq (S.in_range hn hl J he)
  rw [LinearMap.finrank_range_of_inj hi,
    LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp (D_vanish_step h hn hl))]

omit S in
lemma same_right (S' : Sole (revOp h) e) (hn : 2 ≤ n) (hr : D (revOp h) n y = ⊥)
    (J : Jump h (n+1)) (he : ev x e = 0) (hi : Function.Injective (cut h n x)) :
    LinearMap.range (cut h n x) = LinearMap.range (rightCut h n y) := by
  apply Submodule.eq_of_le_of_finrank_eq (reverse_range S' hn hr J he)
  rw [LinearMap.finrank_range_of_inj hi,LinearMap.finrank_range_of_inj
    (right_injective.mpr (D_vanish_step _ hn hr))]


/-- A single injective last cut through the incoming ray contains
the images of all first cuts, including the singular choices. -/
lemma fixed_left (hn : 2 ≤ n) (hd : dim h n = 0) (J : Jump h (n+1))
    (he : ev y a = 0) (hi : Function.Injective (rightCut h n y)) (Φ : GS h (n+1)) :
    fronts Φ ≤ LinearMap.range (rightCut h n y) := by
  intro Ψ hΨ
  by_contra ht
  have hm : ¬ LinearMap.range (headCut Φ) ≤ LinearMap.range (rightCut h n y) :=
    fun hf => ht (hf hΨ)
  obtain ⟨l,hl,h₁⟩ := (often_zero hd).meet (AvoidSubspace hm)
  rw [S.same_left hn hl J he hi] at h₁
  exact h₁ (LinearMap.mem_range_self _ Φ)

omit S in
lemma fixed_right (S' : Sole (revOp h) e) (hn : 2 ≤ n) (hd : dim (revOp h) n = 0)
    (J : Jump h (n+1)) (he : ev x e = 0) (hi : Function.Injective (cut h n x))
    (Φ : GS h (n+1)) : backs Φ ≤ LinearMap.range (cut h n x) := by
  intro Ψ hΨ
  by_contra ht
  have hm : ¬ LinearMap.range (tailCut Φ) ≤ LinearMap.range (cut h n x) :=
    fun hf => ht (hf hΨ)
  obtain ⟨r,hr,h₁⟩ := (often_zero hd).meet (AvoidSubspace hm)
  rw [same_right S' hn hr J he hi] at h₁
  exact h₁ (LinearMap.mem_range_self _ Φ)

lemma all_left (hn : 2 ≤ n) (hl : D h n x = ⊥) (J : Jump h (n+1))
    (he : ev y a = 0) (hi : Function.Injective (rightCut h n y)) (u : V) :
    LinearMap.range (cut h n u) ≤ LinearMap.range (cut h n x) := by
  have hd := (dim_zero_iff h n).mpr ⟨x,hl⟩
  rw [← S.same_left hn hl J he hi]
  rintro _ ⟨Φ,rfl⟩
  exact S.fixed_left hn hd J he hi Φ (LinearMap.mem_range_self (headCut Φ) u)

omit S in
lemma all_right (S' : Sole (revOp h) e) (hn : 2 ≤ n) (hr : D (revOp h) n y = ⊥)
    (J : Jump h (n+1)) (he : ev x e = 0) (hi : Function.Injective (cut h n x)) (v : V) :
    LinearMap.range (rightCut h n v) ≤ LinearMap.range (rightCut h n y) := by
  have hd := (dim_zero_iff _ n).mpr ⟨y,hr⟩
  rw [← same_right S' hn hr J he hi]
  rintro _ ⟨Φ,rfl⟩
  exact fixed_right S' hn hd J he hi Φ (LinearMap.mem_range_self (tailCut Φ) v)

theorem pencil (hn : 2 ≤ n) (hd : dim h n = 0) (J : Jump h (n+1)) :
    ¬ Fixed (revOp h) a n := by
  rintro ⟨r,he,hr⟩
  have hi := right_injective.mpr (D_vanish_step _ hn hr)
  obtain ⟨Φ,u,hΦ⟩ := miss_first_slice hn hr J.1
  exact hΦ (S.fixed_left hn hd J he hi Φ (LinearMap.mem_range_self (headCut Φ) u))

omit S in
theorem opposite_pencil (S' : Sole (revOp h) e) (hn : 2 ≤ n) (hd : dim (revOp h) n = 0)
    (J : Jump h (n+1)) : ¬ Fixed h e n := by
  have hh := S'.pencil hn hd ((jump_reverse _ _).mpr J)
  rwa [twice_rev] at hh

lemma no_late (hm : 2 ≤ m) (hd : dim h m = 0) (hn : m ≤ n)
    (hf : Fixed (revOp h) a n) : NoLaterJump h n := by
  rintro (_|i) hi hj
  · omega
  have he : n ≤ i := Nat.le_of_lt_succ hi
  exact S.pencil (hm.trans (hn.trans he)) (dim_zero_of_le _ hm (hn.trans he) hd)
    hj (hf.later (hm.trans hn) he)

end Sole

/-! ## Exceptional cut and the next nonzero incoming class -/

lemma cut_miss_axis (hn : 2 ≤ n) (hr : D (revOp h) n y = ⊥) (J : Jump h (n+1))
    (S : Sole (revOp h) e) (he : ev x e = 1) :
    ∃ Φ : GS h (n+1), cut h n x Φ ∉ LinearMap.range (rightCut h n y) := by
  obtain ⟨Φ,u,hΦ⟩ := miss_first_slice hn hr J.1
  refine ⟨Φ,?_⟩
  intro hx
  have hu : ev (u - ev u e • x) e = 0 := by
    rw [ev_diff,ev_comm (_ • _),map_smul,ev_comm e x,he,smul_eq_mul,mul_one,sub_self]
  have ht := Sole.reverse_range S hn hr J hu
    (LinearMap.mem_range_self (cut h n (u - ev u e • x)) Φ)
  rw [← head_val,map_sub,map_smul,head_val,head_val] at ht
  have hh := Submodule.add_mem _ ht (Submodule.smul_mem _ (ev u e) hx)
  rw [sub_add_cancel] at hh
  exact hΦ hh

lemma cut_miss_opposite (hn : 2 ≤ n) (hl : D h n x = ⊥) (J : Jump h (n+1))
    (S : Sole h e) (he : ev y e = 1) :
    ∃ Φ : GS h (n+1), rightCut h n y Φ ∉ LinearMap.range (cut h n x) := by
  obtain ⟨Φ,hΦ⟩ := miss_step hn hl J.1
  by_contra! hh
  apply hΦ
  apply cut_lift hn hl
  intro u
  have hu : ev (u - ev u e • y) e = 0 := by
    rw [ev_diff,ev_comm (_ • _),map_smul,ev_comm e y,he,smul_eq_mul,mul_one,sub_self]
  have ht := S.in_range hn hl J hu
    (LinearMap.mem_range_self (rightCut h n (u - ev u e • y)) Φ)
  rw [← tail_val,map_sub,map_smul,tail_val,tail_val] at ht
  have he' := Submodule.add_mem _ ht (Submodule.smul_mem _ (ev u e) (hh Φ))
  rwa [sub_add_cancel] at he'

/-- Zero on a line is equivalent to having zero evaluation on its
chosen representative, even with no nonzero hypothesis on x. -/
lemma cut_le_iff (hn : 2 ≤ n) (hr : D (revOp h) n y = ⊥) (J : Jump h (n+1))
    (S : Sole (revOp h) e) (x : V) :
    LinearMap.range (cut h n x) ≤ LinearMap.range (rightCut h n y) ↔ ev x e = 0 := by
  refine ⟨?_,Sole.reverse_range S hn hr J⟩
  intro hx
  by_contra hu
  have ht : ev ((ev x e)⁻¹ • x) e = 1 := by
    rw [ev_comm,map_smul,ev_comm e x,smul_eq_mul,inv_mul_cancel₀ hu]
  obtain ⟨Φ,hΦ⟩ := cut_miss_axis hn hr J S ht
  apply hΦ
  rw [← head_val,map_smul,head_val]
  exact Submodule.smul_mem _ _ (hx (LinearMap.mem_range_self _ _))

lemma last_le_iff (hn : 2 ≤ n) (hl : D h n x = ⊥) (J : Jump h (n+1))
    (S : Sole h e) (y : V) :
    LinearMap.range (rightCut h n y) ≤ LinearMap.range (cut h n x) ↔ ev y e = 0 := by
  refine ⟨?_,S.in_range hn hl J⟩
  intro hy
  by_contra hu
  have ht : ev ((ev y e)⁻¹ • y) e = 1 := by
    rw [ev_comm,map_smul,ev_comm e y,smul_eq_mul,inv_mul_cancel₀ hu]
  obtain ⟨Φ,hΦ⟩ := cut_miss_opposite hn hl J S ht
  apply hΦ
  rw [← tail_val,map_smul,tail_val]
  exact Submodule.smul_mem _ _ (hy (LinearMap.mem_range_self _ _))

end Twin

namespace Twin
section Hyperplane
variable {G J : Type} [AddCommGroup G] [Module ℂ G] [FiniteDimensional ℂ G]
  [AddCommGroup J] [Module ℂ J] [FiniteDimensional ℂ J]
  {S : Submodule ℂ G} {Φ Ψ : G}

lemma residue_multiple (hd : finrank ℂ S + 1 = finrank ℂ G) (hp : Φ ∉ S) (Ψ : G) :
    ∃ a : ℂ, Ψ - a • Φ ∈ S := by
  have hh := Submodule.finrank_quotient_add_finrank S
  obtain ⟨e⟩ := exists_coordinate (G ⧸ S) (by omega)
  have hn : e (S.mkQ Φ) ≠ 0 :=
    e.map_ne_zero_iff.mpr (fun he => hp ((Submodule.Quotient.mk_eq_zero _).mp he))
  refine ⟨e (S.mkQ Ψ) / e (S.mkQ Φ),?_⟩
  rw [← Submodule.Quotient.mk_eq_zero]
  change S.mkQ (Ψ - (e (S.mkQ Ψ) / e (S.mkQ Φ)) • Φ) = 0
  apply e.injective
  rw [map_sub,map_smul,map_sub,map_smul,map_zero,smul_eq_mul,div_mul_cancel₀ _ hn,sub_self]

lemma residue_test (hd : finrank ℂ S + 1 = finrank ℂ G) (hp : Φ ∉ S)
    (f : Dual ℂ G) (hf : ∀ x ∈ S, f x = 0) (hn : f Φ ≠ 0) :
    f Ψ = 0 ↔ Ψ ∈ S := by
  refine ⟨?_,hf _⟩
  intro he
  obtain ⟨a,ha⟩ := residue_multiple hd hp Ψ
  have hh := hf _ ha
  rw [map_sub,map_smul,he,zero_sub,neg_eq_zero,smul_eq_mul] at hh
  rw [(mul_eq_zero.mp hh).resolve_right hn,zero_smul,sub_zero] at ha
  exact ha

omit [FiniteDimensional ℂ G] in
lemma separate_image {L : G →ₗ[ℂ] J} (hi : Function.Injective L) (hp : Φ ∉ S) :
    ∃ f : Dual ℂ J, f (L Φ) ≠ 0 ∧ ∀ x ∈ S, f (L x) = 0 := by
  let T := S.map L
  have hn : T.mkQ (L Φ) ≠ 0 := by
    intro he
    obtain ⟨x,hx,hh⟩ := (Submodule.Quotient.mk_eq_zero T).mp he
    exact hp ((hi hh) ▸ hx)
  obtain ⟨f,hf⟩ := functional_ne hn
  refine ⟨f.comp T.mkQ,hf,?_⟩
  intro x hx
  have he : T.mkQ (L x) = 0 := (Submodule.Quotient.mk_eq_zero T).mpr ⟨x,hx,rfl⟩
  rw [LinearMap.comp_apply,he,map_zero]

end Hyperplane

/-- Reading a functional on contractions as a physical letter
uses the nonconjugated coordinate pairing. -/
def site (Φ : GS h (n+1)) (f : Dual ℂ (GS h n)) : V :=
  fun i => f (headCut Φ (unitV i))

lemma site_eval (Φ : GS h (n+1)) (f : Dual ℂ (GS h n)) (x : V) :
    ev x (site Φ f) = f (cut h n x Φ) := by
  have hh : (∑ i, x i • unitV i) = x := by
    funext j
    simp [Finset.sum_apply,unitV,Pi.single_apply]
  calc
    _ = f (headCut Φ (∑ i, x i • unitV i)) := by
      simp only [ev_apply,site,map_sum,map_smul,smul_eq_mul]
    _ = _ := by rw [hh,head_val]

lemma site_ne {Φ : GS h (n+1)} {f : Dual ℂ (GS h n)}
    (he : f (cut h n x Φ) ≠ 0) : site Φ f ≠ 0 := by
  intro hh
  exact he (by rw [← site_eval,hh,map_zero])

end Twin

lemma Twin.site_vanish {Φ : GS h (n+1)} {f : Dual ℂ (GS h n)} :
    Twin.site Φ f = 0 ↔ ∀ x, f (cut h n x Φ) = 0 := by
  constructor
  · intro he x
    rw [← Twin.site_eval,he,map_zero]
  intro ht
  exact funext fun i => ht (unitV i)

end
end G10
end QR3
end PU2
