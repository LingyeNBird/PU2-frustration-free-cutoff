module

public import PU2.QutritRank3G10BothSecantPaths

@[expose] public section


/-!
# Peeling the two ends in either order

Four commuting squares recover the central tensor. Keep the
two-dimensional spaces of slices of the partly peeled tensors
at the original degrees. This avoids transporting an end rank
through two additional cuts.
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


lemma meet_cuts {Φ : GS h (n+2)} {A B : GS h (n+1)}
    (hx : x ≠ 0) (hy : y ≠ 0) (ha : Begins x Φ A) (hb : Ends y Φ B) :
    ∃ Z, Begins x B Z ∧ Ends y A Z := by
  obtain ⟨u,hu⟩ := test_one hx
  obtain ⟨v,hv⟩ := test_one hy
  have h₁ := ha.later v
  have h₂ := hb.earlier u
  rw [ha,hu,one_smul] at h₂
  rw [hb,hv,one_smul] at h₁
  have hh := h₂ v
  rw [hv,one_smul] at hh
  rw [hh] at h₁
  exact ⟨_,h₁,h₂⟩

lemma peel_both {Φ : GS h (n+4)} {A B : GS h (n+3)} {L R : GS h (n+2)}
    (hx : x ≠ 0) (hy : y ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (ha : Begins x Φ A) (hr : Begins y A R) (hb : Ends u Φ B) (hl : Ends v B L) :
    ∃ S T Z, Begins x L S ∧ Begins y S Z ∧ Ends u R T ∧ Ends v T Z := by
  obtain ⟨C,h₁,h₂⟩ := meet_cuts hx hu ha hb
  obtain ⟨S,h₃,h₄⟩ := meet_cuts hx hv h₁ hl
  obtain ⟨T,h₅,h₆⟩ := meet_cuts hy hu hr h₂
  obtain ⟨Z,h₇,h₈⟩ := meet_cuts hy hv h₅ h₄
  exact ⟨S,T,Z,h₃,h₇,h₆,h₈⟩

lemma tail_mirror_rank (Φ : GS h (n+1)) :
    finrank ℂ (backs Φ) = finrank ℂ (fronts (mirror h (n+1) Φ)) := by
  have he : (backs Φ).map (mirror h n).toLinearMap = fronts (mirror h (n+1) Φ) := by
    apply le_antisymm
    · rintro _ ⟨_,⟨r,rfl⟩,rfl⟩
      exact ⟨r,(mirror_tail Φ r).symm⟩
    rintro _ ⟨r,rfl⟩
    exact ⟨_,⟨r,rfl⟩,mirror_tail Φ r⟩
  rw [← he]
  exact ((backs Φ).equivMapOfInjective _ (mirror h n).injective).finrank_eq

lemma Begins.drop_zero {Φ : GS h (n+2)} {Ψ : GS h (n+1)} (he : Begins x Φ Ψ)
    (hx : x ≠ 0) (hz : rightCut h (n+1) v Φ = 0) : rightCut h n v Ψ = 0 := by
  by_contra hh
  exact (he.later v).nzero hx hh hz

lemma Ends.drop_zero {Φ : GS h (n+2)} {Ψ : GS h (n+1)} (he : Ends x Φ Ψ)
    (hx : x ≠ 0) (hz : cut h (n+1) v Φ = 0) : cut h n v Ψ = 0 := by
  by_contra hh
  exact (he.earlier v).nzero hx hh hz

structure Corner (h : TwoQuditOp 3) (E : Axes z) (c : ℂ) (n : ℕ) where
  v : V
  Z : GS h (n+1)
  S : GS h (n+2)
  T : GS h (n+2)
  L : GS h (n+3)
  R : GS h (n+3)
  left : Begins (first E) L S
  left' : Begins E.a S Z
  right : Ends v R T
  right' : Ends E.b T Z
  nv : ev (X E c) v ≠ 0
  xZ : cut h n E.x Z ≠ 0
  yZ : cut h n E.y Z = 0
  rZ : rightCut h n (X E c) Z = 0
  left_rank : finrank ℂ (backs L) = 2
  right_rank : finrank ℂ (fronts R) = 2

namespace Chart
variable (D : Chart h z E b c p q)
include D

lemma along_e (hv : v ≠ 0) (he : tensorVecQ E.b v ∈ opKerQ h) : ev (X E c) v ≠ 0 := by
  have hm : v ∈ succ h E.b := he
  rw [D.only_Q] at hm
  intro hh
  have hl := ray_ev_zero (ray_of_mem hv hm) ((ev_comm _ _).trans hh)
  rw [ev_comm,read_X,Q,E.point_x,E.point_z] at hl
  apply D.pc
  linear_combination hl

lemma reverse_peel (H : Last h (n+5)) (hl : 14 ≤ n+5) {Φ : GS h (n+5)} (hn : Φ ≠ 0)
    (hd : hilb h (n+4) ≤ 2) :
    ∃ v B L, v ≠ 0 ∧ ev (X E c) v ≠ 0 ∧ Ends v Φ B ∧ Ends E.b B L ∧
      rightCut h (n+2) (X E c) L = 0 ∧ finrank ℂ (backs L) = 2 := by
  obtain ⟨F,ha,_,_,hy,D'⟩ := D.reverse (H.before hl)
  obtain ⟨B,L,P⟩ := D'.peel H.reverse hl ((mirror h _).map_ne_zero_iff.mpr hn)
    ((hilb_reverse _ _).le.trans hd)
  have h₁ := P.fst.mirrored
  have h₂ := P.snd.mirrored
  rw [LinearEquiv.symm_apply_apply] at h₁
  rw [ha] at h₂
  have hx : tensorVecQ E.b (first F) ∈ opKerQ h := by
    rw [← ha]
    exact (edge_rev _ _ _).mp D'.law.first
  refine ⟨first F,_,_,first_ne F,D.along_e (first_ne F) hx,h₁,h₂,?_,?_⟩
  · apply (mirror h _).injective
    rw [mirror_tail,LinearEquiv.apply_symm_apply,← hy,P.plane,map_zero]
  rw [tail_mirror_rank,LinearEquiv.apply_symm_apply,P.rank]

theorem corner (H : Last h (n+5)) (hl : 14 ≤ n+5) (hd : hilb h (n+4) ≤ 2) :
    Nonempty (Corner h E c n) := by
  obtain ⟨ψ,hψ,hg⟩ := H.alive
  let Φ : GS h (n+5) := ⟨ψ,hg⟩
  have hn : Φ ≠ 0 := fun he => hψ (congrArg Subtype.val he)
  obtain ⟨A,R,P⟩ := D.peel H hl hn hd
  obtain ⟨v,B,L,hv,hX,hb,hl',hr,hL⟩ := D.reverse_peel H hl hn hd
  obtain ⟨S,T,Z,hs,hs',ht,ht'⟩ :=
    peel_both (first_ne E) E.na hv E.nb P.fst P.snd hb hl'
  refine ⟨⟨v,Z,S,T,L,R,hs,hs',ht,ht',hX,?_,?_,?_,hL,P.rank⟩⟩
  · intro he
    exact P.full.x_ne P.plane ((ht.earlier E.x).zero ((ht'.earlier E.x).zero he))
  · exact ht'.drop_zero E.nb (ht.drop_zero hv P.plane)
  exact hs'.drop_zero E.na (hs.drop_zero (first_ne E) hr)

end Chart


namespace Corner
variable (C : Corner h E c n)

lemma nz : C.Z ≠ 0 := fun he => C.xZ (by rw [he,map_zero])
lemma ns : C.S ≠ 0 := C.left'.nzero E.na C.nz
lemma nt : C.T ≠ 0 := C.right'.nzero E.nb C.nz
lemma xT : cut h (n+1) E.x C.T ≠ 0 := (C.right'.earlier E.x).nzero E.nb C.xZ

lemma xS : cut h (n+1) E.x C.S = 0 := by rw [C.left',E.xa,zero_smul]
lemma zS : cut h (n+1) z C.S = 0 := by rw [C.left',E.za,zero_smul]
lemma yS : cut h (n+1) E.y C.S = C.Z := by rw [C.left',E.ya,one_smul]

lemma XT : rightCut h (n+1) (X E c) C.T = C.Z := by
  rw [C.right',read_X,E.xb,E.zb,mul_zero,add_zero,one_smul]

lemma XS : rightCut h (n+1) (X E c) C.S = 0 := (C.left'.later _).zero C.rZ

lemma middle_independent : LinearIndependent ℂ ![C.S,C.T] := by
  apply LinearIndependent.pair_iff.mpr
  intro i j he
  have hx := congrArg (cut h (n+1) E.x) he
  rw [map_add,map_smul,map_smul,C.xS,smul_zero,zero_add,map_zero] at hx
  have hj := (smul_eq_zero.mp hx).resolve_right C.xT
  rw [hj,zero_smul,add_zero] at he
  exact ⟨(smul_eq_zero.mp he).resolve_right C.ns,hj⟩

lemma xL {A : GS h (n+2)} (ha : A ∈ backs C.L) : cut h (n+1) E.x A = 0 := by
  obtain ⟨w,rfl⟩ := ha
  rw [tail_val,C.left.later w,first,E.point_x,zero_smul]

lemma zL {A : GS h (n+2)} (ha : A ∈ backs C.L) (he : cut h (n+1) z A = 0) : A = 0 := by
  obtain ⟨w,rfl⟩ := ha
  rw [tail_val,C.left.later w,first,E.point_z,one_smul] at he
  exact (C.left.later w).zero he

lemma left_three {A : GS h (n+2)} (ha : A ∈ backs C.L)
    (he : A + i • C.S + j • C.T = 0) : A = 0 ∧ i = 0 ∧ j = 0 := by
  have hx := congrArg (cut h (n+1) E.x) he
  rw [map_add,map_add,map_smul,map_smul,C.xS,C.xL ha,smul_zero,add_zero,zero_add,map_zero] at hx
  have hj := (smul_eq_zero.mp hx).resolve_right C.xT
  rw [hj,zero_smul,add_zero] at he
  have hz := congrArg (cut h (n+1) z) he
  rw [map_add,map_smul,C.zS,smul_zero,add_zero,map_zero] at hz
  have hA := C.zL ha hz
  rw [hA,zero_add] at he
  exact ⟨hA,(smul_eq_zero.mp he).resolve_right C.ns,hj⟩

lemma drop_R (hu : cut h n u C.Z = 0) : cut h (n+2) u C.R = 0 :=
  (C.right.earlier u).zero ((C.right'.earlier u).zero hu)

lemma left_form {A : GS h (n+2)} (ha : A ∈ backs C.L) :
    ∃ w B, Begins (first E) A B ∧ Begins E.a B (rightCut h n w C.Z) := by
  obtain ⟨w,rfl⟩ := ha
  exact ⟨w,_,C.left.later w,C.left'.later w⟩

lemma right_form {B : GS h (n+2)} (hb : B ∈ fronts C.R) :
    ∃ w A, Ends C.v B A ∧ Ends E.b A (cut h n w C.Z) := by
  obtain ⟨w,rfl⟩ := hb
  exact ⟨w,_,C.right.earlier w,C.right'.earlier w⟩

lemma right_detect {B : GS h (n+2)} (hb : B ∈ fronts C.R)
    (he : rightCut h n (X E c) (rightCut h (n+1) (X E c) B) = 0) : B = 0 := by
  obtain ⟨w,rfl⟩ := hb
  rw [head_val,← cuts_commute,← cuts_commute,C.right,map_smul,C.XT,map_smul] at he
  exact C.drop_R (Mixed.cancel C.nv he)

end Corner

section Linear
variable {G : Type} [AddCommGroup G] [Module ℂ G] [FiniteDimensional ℂ G]

def sum_four (L R : Submodule ℂ G) (S T : G) : (↥L × ℂ × ℂ × ↥R) →ₗ[ℂ] G where
  toFun v := v.1.val + v.2.1 • S + v.2.2.1 • T + v.2.2.2.val
  map_add' u v := by
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,add_smul]
    abel
  map_smul' c v := by
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,smul_add,
      RingHom.id_apply,smul_eq_mul,smul_smul]

def Separate (L R : Submodule ℂ G) (S T : G) :=
  ∀ U ∈ L, ∀ i j : ℂ, ∀ V ∈ R, U + i • S + j • T + V = 0 →
    U = 0 ∧ i = 0 ∧ j = 0 ∧ V = 0

omit [FiniteDimensional ℂ G] in
lemma sum_four_inj {L R : Submodule ℂ G} {S T : G} (he : Separate L R S T) :
    Function.Injective (sum_four L R S T) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨U,i,j,V⟩ hh
  obtain ⟨hu,hi,hj,hv⟩ := he U.val U.property i j V.val V.property hh
  have hu' : U = 0 := Subtype.ext hu
  have hv' : V = 0 := Subtype.ext hv
  rw [hu',hi,hj,hv']
  rfl

theorem six_independent {L R : Submodule ℂ G} {S T : G} (hl : finrank ℂ L = 2)
    (hr : finrank ℂ R = 2) (he : Separate L R S T) : 6 ≤ finrank ℂ G := by
  have hh := LinearMap.finrank_le_finrank_of_injective (sum_four_inj he)
  simpa only [Module.finrank_prod,Module.finrank_self,hl,hr,Nat.reduceAdd] using hh

end Linear

namespace Corner
variable (C : Corner h E c n)

def Fourth (C : Corner h E c n) :=
  ∀ U ∈ backs C.L, ∀ i j : ℂ, ∀ V ∈ fronts C.R, U + i • C.S + j • C.T + V = 0 → V = 0

lemma separate (he : C.Fourth) : Separate (backs C.L) (fronts C.R) C.S C.T := by
  intro U hU i j V hV hh
  have hv := he U hU i j V hV hh
  rw [hv,add_zero] at hh
  obtain ⟨hu,hi,hj⟩ := C.left_three hU hh
  exact ⟨hu,hi,hj,hv⟩

lemma six (he : C.Fourth) : 6 ≤ hilb h (n+2) :=
  six_independent C.left_rank C.right_rank (C.separate he)

end Corner
end Twin

namespace Twin.Corner
variable {E : Axes z} {c : ℂ}
variable (C : Corner h E c (n+1))

/-- Regard the two final cuts as a single projection on the four
summands in degree N-3. -/
def project (_C : Corner h E c (n+1)) :
    GS h (n+3) →ₗ[ℂ] GS h (n+1) :=
  (rightCut h (n+1) (X E c)).comp (rightCut h (n+2) (X E c))

lemma project_eq (U : GS h (n+3)) : C.project U =
    rightCut h (n+1) (X E c) (rightCut h (n+2) (X E c) U) := rfl

lemma project_S : C.project C.S = 0 := by
  rw [C.project_eq,C.XS,map_zero]

lemma project_T : C.project C.T = 0 := by
  rw [C.project_eq,C.XT,C.rZ]

lemma project_R (u : V) :
    C.project (cut h (n+3) u C.R) = ev (X E c) C.v • cut h (n+1) u C.Z := by
  rw [C.project_eq,← cuts_commute,← cuts_commute,C.right,map_smul,C.XT,map_smul]

lemma project_compare {U V₀ : GS h (n+3)} {i j : ℂ}
    (he : U + i • C.S + j • C.T + V₀ = 0) :
    C.project U = -C.project V₀ := by
  have hh := congrArg C.project he
  rw [map_add,map_add,map_add,map_smul,map_smul,C.project_S,C.project_T,
    smul_zero,smul_zero,add_zero,add_zero,map_zero] at hh
  exact eq_neg_of_add_eq_zero_left hh

def TestFourth (C : Corner h E c (n+1)) :=
  ∀ u w : V, C.project (rightCut h (n+3) w C.L) =
    -ev (X E c) C.v • cut h (n+1) u C.Z → cut h (n+1) u C.Z = 0

lemma reduce_fourth (he : C.TestFourth) : C.Fourth := by
  intro U hU i j V₀ hV ht
  obtain ⟨w,rfl⟩ := hU
  obtain ⟨u,rfl⟩ := hV
  have hh := C.project_compare ht
  rw [head_val,tail_val,C.project_R] at hh
  apply C.drop_R
  exact he u w (by rw [hh]; module)

theorem count_of_test (he : C.TestFourth) : 6 ≤ hilb h (n+3) :=
  C.six (C.reduce_fourth he)

lemma project_injective_on {A B : GS h (n+3)} (ha : A ∈ fronts C.R)
    (hb : B ∈ fronts C.R) (he : C.project A = C.project B) : A = B := by
  apply sub_eq_zero.mp
  apply C.right_detect ((fronts C.R).sub_mem ha hb)
  rw [← C.project_eq,map_sub,he,sub_self]

lemma projected_zero {U V₀ : GS h (n+3)} {i j : ℂ}
    (hu : U ∈ backs C.L) (hv : V₀ ∈ fronts C.R)
    (he : U + i • C.S + j • C.T + V₀ = 0) (hz : C.project U = 0) :
    U = 0 ∧ i = 0 ∧ j = 0 ∧ V₀ = 0 := by
  have ht := C.project_compare he
  rw [hz,eq_comm,neg_eq_zero] at ht
  have hh := C.right_detect hv ht
  rw [hh,add_zero] at he
  obtain ⟨h₁,h₂,h₃⟩ := C.left_three hu he
  exact ⟨h₁,h₂,h₃,hh⟩

end Twin.Corner

namespace Twin.Corner
variable {E : Axes z} {c : ℂ}
variable (C : Corner h E c (n+1))

/-- Form of a possible lost dimension after the double projection. -/
lemma overlap (he : ¬ C.Fourth) :
    ∃ u w : V, cut h (n+1) u C.Z ≠ 0 ∧ C.project (rightCut h (n+3) w C.L) =
      -ev (X E c) C.v • cut h (n+1) u C.Z := by
  have hh : ¬ C.TestFourth := fun ht => he (C.reduce_fourth ht)
  unfold TestFourth at hh
  push Not at hh
  obtain ⟨u,w,h₁,h₂⟩ := hh
  exact ⟨u,w,h₂,h₁⟩

lemma small_overlap (hd : hilb h (n+3) < 6) :
    ∃ u w : V, cut h (n+1) u C.Z ≠ 0 ∧ C.project (rightCut h (n+3) w C.L) =
      -ev (X E c) C.v • cut h (n+1) u C.Z :=
  C.overlap (fun he => (Nat.not_le.mpr hd) (C.six he))

end Twin.Corner

end
end G10
end QR3
end PU2
