module

public import PU2.QutritRank3G10BothSecantEnds
public import PU2.QutritRank3G10BothKernelsPencil
public import PU2.QutritRank3G10OffBinaryPaths

@[expose] public section


/-!
# The two fixed kernels at the jump from seven to eight

The first and last cut ranges in degree six each have codimension
one. After fixing a good cut on each side the respective ranges
contain *all* cuts on that side. A separating functional in degree
five then reads a physical successor of the reverse branch. This
successor is Q, on which the specified first covector is nonzero.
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


namespace Chart
variable (D : Chart h z E b c p q)
include D

lemma block_forward : Blocks h E.a := by
  intro n hn J
  exact D.sole.pencil (by omega) (dim_zero_of_le h (by decide) hn D.dimensions.2.1) J

lemma block_backward (hf : IsFF1DOpenQ h 14) : Blocks (revOp h) E.b := by
  intro n hn J
  exact D.sole_back.pencil (by omega) (dim_zero_of_le _ (by decide) hn (D.both_vanish hf).2) J

lemma forced (hf : IsFF1DOpenQ h 14) : Final h E.a E.b (Q E b p q) :=
  D.final_jump hf D.block_forward (D.block_backward hf)

end Chart

/-- The images here are in degree six. A good cut is already
injective from degree six to five. A specified cut through a
branch need only be injective from degree seven to six. -/
structure Coupled (h : TwoQuditOp 3) (l r : V) : Prop where
  left : Function.Injective (cut h 5 l)
  right : Function.Injective (rightCut h 5 r)
  all_first : ∀ u, LinearMap.range (cut h 6 u) ≤ LinearMap.range (cut h 6 l)
  all_last : ∀ v, LinearMap.range (rightCut h 6 v) ≤ LinearMap.range (rightCut h 6 r)


namespace Final
variable {a e v : V} (F : Final h a e v)
include F

lemma coupled_at (S : Sole h a) (T : Sole (revOp h) e)
    (hx : Function.Injective (cut h 5 x)) (hy : Function.Injective (rightCut h 5 y)) :
    Coupled h x y := by
  obtain ⟨w,ha,hi⟩ := F.right.right
  obtain ⟨z,he,_,hj,_⟩ := F.left_choice
  exact ⟨hx,hy,S.all_left (n := 6) (by decide) (LinearMap.ker_eq_bot.mpr hx) F.jump ha hi,
    Sole.all_right T (n := 6) (by decide) (right_injective.mp hy) F.jump he hj⟩

lemma coupled (S : Sole h a) (T : Sole (revOp h) e) : ∃ x y, Coupled h x y := by
  obtain ⟨x,hx⟩ := F.good_left
  obtain ⟨y,hy⟩ := F.good_right
  exact ⟨x,y,F.coupled_at S T hx hy⟩

lemma toward_e (T : Sole (revOp h) e) (hy : Function.Injective (rightCut h 5 y))
    (he : ev w e = 0) (Φ : GS h 7) : cut h 6 w Φ ∈ LinearMap.range (rightCut h 6 y) :=
  Sole.reverse_range T (n := 6) (by decide) (right_injective.mp hy) F.jump he
    (LinearMap.mem_range_self _ Φ)

lemma outside_e (T : Sole (revOp h) e) (hy : Function.Injective (rightCut h 5 y))
    (he : ev w e = 1) : ∃ Φ : GS h 7, cut h 6 w Φ ∉ LinearMap.range (rightCut h 6 y) :=
  cut_miss_axis (n := 6) (by decide) (right_injective.mp hy) F.jump T he

end Final

namespace Coupled
variable (C : Coupled h x y)
include C

lemma first_in (Φ : GS h 7) (u : V) : cut h 6 u Φ ∈ LinearMap.range (cut h 6 x) :=
  C.all_first u (LinearMap.mem_range_self _ Φ)

lemma last_in (Φ : GS h 7) (v : V) : rightCut h 6 v Φ ∈ LinearMap.range (rightCut h 6 y) :=
  C.all_last v (LinearMap.mem_range_self _ Φ)

/-- A first cut followed by an arbitrary last cut factors through
the two fixed contractions. No choice of linear section is used. -/
lemma rectangle (Φ : GS h 7) (u v : V) :
    ∃ Ω : GS h 7, cut h 5 u (rightCut h 6 v Φ) = cut h 5 x (rightCut h 6 y Ω) := by
  obtain ⟨Ψ,hΨ⟩ := C.first_in Φ u
  obtain ⟨Ω,hΩ⟩ := C.last_in Ψ v
  exact ⟨Ω,by rw [cuts_commute,← hΨ,← cuts_commute,← hΩ]⟩

lemma slice {Φ : GS h 6} (hm : Φ ∈ LinearMap.range (rightCut h 6 y)) (u : V) :
    cut h 5 u Φ ∈ (LinearMap.range (rightCut h 6 y)).map (cut h 5 x) := by
  obtain ⟨Ψ,rfl⟩ := hm
  obtain ⟨Ω,hΩ⟩ := C.rectangle Ψ u y
  exact ⟨_,LinearMap.mem_range_self _ Ω,hΩ.symm⟩

lemma first_slice {Φ : GS h 6} (hm : Φ ∈ LinearMap.range (cut h 6 x)) (v : V) :
    rightCut h 5 v Φ ∈ (LinearMap.range (cut h 6 x)).map (rightCut h 5 y) := by
  obtain ⟨Ψ,rfl⟩ := hm
  obtain ⟨Ω,hΩ⟩ := C.rectangle Ψ x v
  rw [cuts_commute,cuts_commute] at hΩ
  exact ⟨_,LinearMap.mem_range_self _ Ω,hΩ.symm⟩

omit C in
lemma equal_images : (LinearMap.range (rightCut h 6 y)).map (cut h 5 x) =
    (LinearMap.range (cut h 6 x)).map (rightCut h 5 y) := by
  apply le_antisymm
  · rintro _ ⟨_,⟨Ψ,rfl⟩,rfl⟩
    exact ⟨_,LinearMap.mem_range_self _ Ψ,(cuts_commute Ψ x y).symm⟩
  rintro _ ⟨_,⟨Ψ,rfl⟩,rfl⟩
  exact ⟨_,LinearMap.mem_range_self _ Ψ,cuts_commute Ψ x y⟩

lemma zero_site {f : Dual ℂ (GS h 5)} (hf : ∀ Ψ ∈ LinearMap.range (rightCut h 6 y),
    f (cut h 5 x Ψ) = 0) {Φ : GS h 6} (hm : Φ ∈ LinearMap.range (rightCut h 6 y)) :
    site Φ f = 0 := by
  apply site_vanish.mpr
  intro u
  obtain ⟨Ψ,hΨ,hΨ'⟩ := C.slice hm u
  rw [← hΨ']
  exact hf Ψ hΨ

lemma separation {A : GS h 6} (ha : A ∉ LinearMap.range (rightCut h 6 y)) :
    ∃ f : Dual ℂ (GS h 5), site A f ≠ 0 ∧
      ∀ Φ ∈ LinearMap.range (rightCut h 6 y), site Φ f = 0 := by
  obtain ⟨f,hf,hg⟩ := separate_image C.left ha
  exact ⟨f,site_ne hf,fun _ hm => C.zero_site hg hm⟩

/-! ### The two fixed kernels in dual notation

The original fixed lines are annihilators of the above ranges.
In particular, the common kernels are the full left and right
annihilators in degree six. -/

open Kernel

def post (r : V) : A h n →ₗ[ℂ] A h (n+1) where
  toFun f := f.comp (rightCut h n r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit C in
lemma post_apply (r : V) (f : A h n) (Φ : GS h (n+1)) :
    post r f Φ = f (rightCut h n r Φ) := rfl

omit C in
lemma post_ker (h : TwoQuditOp 3) (r : V) (n : ℕ) :
    LinearMap.ker (post r : A h n →ₗ[ℂ] A h (n+1)) =
      (LinearMap.range (rightCut h n r)).dualAnnihilator := by
  ext f
  rw [LinearMap.mem_ker,Submodule.mem_dualAnnihilator]
  constructor
  · intro he
    rintro _ ⟨Φ,rfl⟩
    exact LinearMap.congr_fun he Φ
  intro he
  exact LinearMap.ext fun Φ => he _ (LinearMap.mem_range_self _ Φ)

lemma all_pre {f : A h 6} : pre x f = 0 ↔ ∀ u, pre u f = 0 := by
  refine ⟨?_,fun he => he x⟩
  intro he u
  apply LinearMap.ext
  intro Φ
  obtain ⟨Ψ,hΨ⟩ := C.first_in Φ u
  rw [apply_pre,← hΨ,← apply_pre,he,LinearMap.zero_apply,LinearMap.zero_apply]

lemma all_post {f : A h 6} : post y f = 0 ↔ ∀ u, post u f = 0 := by
  refine ⟨?_,fun he => he y⟩
  intro he u
  apply LinearMap.ext
  intro Φ
  obtain ⟨Ψ,hΨ⟩ := C.last_in Φ u
  rw [post_apply,← hΨ,← post_apply,he,LinearMap.zero_apply,LinearMap.zero_apply]

lemma pre_dimension {a e v : V} (F : Final h a e v) : nullity h x 6 = 1 := by
  have hi : D h 7 x = ⊥ := D_vanish_step _ (by decide : 2 ≤ 6)
    (LinearMap.ker_eq_bot.mpr C.left)
  have h₀ : Kernel.count h x 7 = 0 := by rw [Kernel.count,hi,finrank_bot]
  have ht : Kernel.count h x 7 + hilb h 6 = hilb h 7 + nullity h x 6 := cut_dual h x 6
  rw [h₀,F.h6,F.h7] at ht
  omega

lemma post_dimension {a e v : V} (F : Final h a e v) :
    finrank ℂ (LinearMap.ker (post y : A h 6 →ₗ[ℂ] A h 7)) = 1 := by
  have hh := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range (rightCut h 6 y))
  rw [post_ker]
  exact Nat.add_left_cancel (hh.trans (F.last_quotient y C.right).symm)

lemma pre_fixed {x' y' : V} (C' : Coupled h x' y') :
    LinearMap.ker (pre x : A h 6 →ₗ[ℂ] A h 7) = LinearMap.ker (pre x') := by
  ext f
  rw [LinearMap.mem_ker,LinearMap.mem_ker,C.all_pre,C'.all_pre]

lemma post_fixed {x' y' : V} (C' : Coupled h x' y') :
    LinearMap.ker (post y : A h 6 →ₗ[ℂ] A h 7) = LinearMap.ker (post y') := by
  ext f
  rw [LinearMap.mem_ker,LinearMap.mem_ker,C.all_post,C'.all_post]

omit C in
lemma commute (x y : V) (f : A h n) : pre x (post y f) = post y (pre x f) := by
  apply LinearMap.ext
  intro Φ
  rw [apply_pre,post_apply,post_apply,apply_pre,cuts_commute]

lemma mixed_zero {f : A h 5} (hf : post y (pre x f) = 0) (u v : V) :
    post v (pre u f) = 0 := by
  rw [← commute] at hf
  have hh := C.all_pre.mp hf u
  rw [commute] at hh
  exact C.all_post.mp hh v

end Coupled

/-! ## The exposed physical letter

Evaluate the three rows on a seven-site tensor with a nonzero
first x class. The other two classes are zero. The W and Λ rows
therefore vanish on the site obtained by evaluating the remaining
five positions. -/

structure Witness (h : TwoQuditOp 3) (E : Axes z) (r : V) where
  Φ : GS h 7
  f : Dual ℂ (GS h 5)
  outside : cut h 6 E.x Φ ∉ LinearMap.range (rightCut h 6 r)
  nz : site (cut h 6 E.x Φ) f ≠ 0
  vanish : ∀ Ψ ∈ LinearMap.range (rightCut h 6 r), site Ψ f = 0
  y_mem : cut h 6 E.y Φ ∈ LinearMap.range (rightCut h 6 r)
  z_mem : cut h 6 z Φ ∈ LinearMap.range (rightCut h 6 r)

namespace Witness
variable (M : Witness h E y)
include M

def letter (M : Witness h E y) := site (cut h 6 E.x M.Φ) M.f

lemma letter_ne : M.letter ≠ 0 := M.nz

lemma read (u : V) : ev u M.letter = M.f (cut h 5 u (cut h 6 E.x M.Φ)) := site_eval _ _ _

lemma read_y (u : V) : M.f (cut h 5 u (cut h 6 E.y M.Φ)) = 0 :=
  site_vanish.mp (M.vanish _ M.y_mem) u

lemma read_z (u : V) : M.f (cut h 5 u (cut h 6 z M.Φ)) = 0 :=
  site_vanish.mp (M.vanish _ M.z_mem) u

lemma read_range (u : V) (Ψ : GS h 6) (hm : Ψ ∈ LinearMap.range (rightCut h 6 y)) :
    M.f (cut h 5 u Ψ) = 0 := site_vanish.mp (M.vanish _ hm) u

lemma W_zero (D : Chart h z E b c p q) : ev (W E b) M.letter = 0 := by
  rw [M.read,(D.slots M.Φ).xw,map_smul,M.read_z,smul_zero]

lemma y_zero (D : Chart h z E b c p q) :
    -p * ev E.y M.letter = σ b p q * ev z M.letter := by
  have hh := congrArg M.f (D.slots M.Φ).wy
  simp only [map_sub,map_smul,smul_eq_mul,M.read_y,M.read_z] at hh
  rw [M.read,M.read]
  linear_combination hh

lemma lam_zero (D : Chart h z E b c p q) : ev (lam E p q) M.letter = 0 := by
  have hw := M.W_zero D
  rw [read_W] at hw
  have hy := M.y_zero D
  unfold σ at hy
  rw [read_lam]
  linear_combination -p * hw - hy

lemma direction (D : Chart h z E b c p q) : ray M.letter = ray (Q E b p q) :=
  ray_of_mem M.letter_ne (D.point_eq (M.W_zero D) (M.lam_zero D))

lemma Q_test (D : Chart h z E b c p q) (hu : ev u (Q E b p q) ≠ 0) :
    M.f (cut h 5 u (cut h 6 E.x M.Φ)) ≠ 0 := by
  rw [← M.read]
  intro hh
  exact hu ((ev_comm _ _).trans (ray_ev_zero (M.direction D) ((ev_comm _ _).trans hh)))


/-- Testing a single vector outside the range suffices because the
last-cut range has codimension one. -/
lemma detects (D : Chart h z E b c p q) (F : Final h E.a E.b (Q E b p q))
    (hr : Function.Injective (rightCut h 5 y)) (hu : ev u (Q E b p q) ≠ 0) (Ψ : GS h 6) :
    M.f (cut h 5 u Ψ) = 0 ↔ Ψ ∈ LinearMap.range (rightCut h 6 y) :=
  residue_test (F.last_quotient y hr) M.outside (M.f.comp (cut h 5 u))
    (M.read_range u) (M.Q_test D hu)

lemma lifts (D : Chart h z E b c p q) (F : Final h E.a E.b (Q E b p q))
    (hr : Function.Injective (rightCut h 5 y)) (hu : ev u (Q E b p q) ≠ 0)
    (Ψ : GS h 6) (ht : cut h 5 u Ψ = 0) :
    Ψ ∈ LinearMap.range (rightCut h 6 y) :=
  (M.detects D F hr hu Ψ).mp (by rw [ht,map_zero])

lemma inj_at_six (D : Chart h z E b c p q) (F : Final h E.a E.b (Q E b p q))
    (hr : Function.Injective (rightCut h 5 y)) (hu : ev u (Q E b p q) ≠ 0)
    (hi : Function.Injective (cut h 6 u)) : Function.Injective (cut h 5 u) := by
  rw [injective_iff_map_eq_zero]
  intro Ψ ht
  by_contra hn
  exact Final.outside hi hr hn ht (M.lifts D F hr hu _ ht)

lemma on_pencil (D : Chart h z E b c p q) (F : Final h E.a E.b (Q E b p q))
    (hr : Function.Injective (rightCut h 5 y)) (hu : ev u (Q E b p q) ≠ 0)
    (he : ev u E.b = 0) (hi : Function.Injective (cut h 6 u)) : Fixed h E.b 6 :=
  ⟨u,he,LinearMap.ker_eq_bot.mpr (M.inj_at_six D F hr hu hi)⟩

lemma exclude (D : Chart h z E b c p q) (F : Final h E.a E.b (Q E b p q))
    (hr : Function.Injective (rightCut h 5 y)) : False := by
  obtain ⟨u,he,hu,hi,_⟩ := F.left_choice
  exact F.incoming (M.on_pencil D F hr hu he hi)

end Witness

namespace Chart
variable (D : Chart h z E b c p q)
include D

lemma witness (F : Final h E.a E.b (Q E b p q)) (C : Coupled h x y) :
    Nonempty (Witness h E y) := by
  obtain ⟨Φ,hΦ⟩ := F.outside_e D.sole_back C.right E.xb
  obtain ⟨f,hf,hg⟩ := C.separation hΦ
  exact ⟨⟨Φ,f,hΦ,hf,hg,F.toward_e D.sole_back C.right E.yb Φ,
    F.toward_e D.sole_back C.right E.zb Φ⟩⟩

theorem fixed_contradiction (F : Final h E.a E.b (Q E b p q)) : False := by
  obtain ⟨x,y,C⟩ := F.coupled D.sole D.sole_back
  obtain ⟨M⟩ := D.witness F C
  exact M.exclude D F C.right

/-- The two-sided secant chart has no finite system surviving to
fourteen. Both zero and nonzero values of the pencil determinants
are included. -/
theorem cutoff : ¬ IsFF1DOpenQ h 14 := fun hf => D.fixed_contradiction (D.forced hf)

end Chart

/-- The case remaining in the mixed reduction. -/
theorem solve (h : TwoQuditOp 3) : TwinTest h := by
  intro z E b c p q H hb hf
  exact (of_outer H hb hf).cutoff hf

end Twin

end
end G10
end QR3
end PU2
