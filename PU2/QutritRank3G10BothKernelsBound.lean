module

public import PU2.QutritRank3G10BothKernelsSmall
public import PU2.QutritRank3G10BothKernelsSystem

@[expose] public section


/-!
# The degree-four bound and the sixth Hilbert value

Carry a scalar witness for each kernel vector. In the ordinary
system this is the pivot from the first pair. In the smaller
system it comes from the second pair or from the z coefficient.
Combining the witnesses proves the rank bound on the original
kernel without any uniqueness assumption on the lifts.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : QBranch.V} {m n : ℕ}

open Module
namespace Twin
namespace Kernel
variable {E : Axes z} {b c p q r s i j a d l m₀ : ℂ}

variable {μ : ℂ} {Z Z' : A h 4}

structure Data (h : TwoQuditOp 3) (E : Axes z) (b c p q l μ : ℂ) (Z : A h 4) where
  B : A h 2
  L : A h 2
  f : A h 1
  H : A h 1
  U : A h 1
  V : A h 1
  j : A h 0
  t : A h 0
  red : Reduced E b c p q l μ Z B L f H U V
  rel : Link E b c p q (alpha b c p q l μ) U V H j t

namespace Data
variable (D : Chart h z E b c p q) (J₀ : Choice b p q l μ)

lemma get (D : Chart h z E b c p q) (J₀ : Choice b p q l μ)
    (he : pre (letter E p l μ) Z = 0) : Nonempty (Data h E b c p q l μ Z) := by
  obtain ⟨B,L,f,H,U,V,R⟩ := reduction D (n := 1) (by decide) J₀ he
  obtain ⟨j,t,I⟩ := R.link_lift D
  exact ⟨⟨B,L,f,H,U,V,j,t,R,I⟩⟩

variable (M : Data h E b c p q l μ Z)

lemma combo_zero (M' : Data h E b c p q l μ Z') (J₀ : Choice b p q l μ)
    (x y : ℂ) (hf : x • M.f + y • M'.f = 0) (hh : x • M.H + y • M'.H = 0) :
    x • Z + y • Z' = 0 :=
  ((M.red.scale x).plus (M'.red.scale y)).zero J₀ hf hh

lemma mod_last : ModRow E b c p q (alpha b c p q l μ) M.H M.j M.t := M.rel.congr

include D J₀

lemma exceptional (ha : alpha b c p q l μ = 0) (hj : M.j = 0) (ht : M.t = 0)
    (hf : M.f = 0) : M.H = 0 := by
  have hu := M.rel.one
  rw [hj,ht,raised,map_zero,map_zero,neg_zero,add_zero] at hu
  have hv := M.rel.two
  rw [hj,ht,row_zero,ha,zero_smul,add_zero] at hv
  exact M.red.zero_case D J₀ ha hu (Mixed.cancel (sub_ne_zero.mpr D.gap) hv) hf

def Ordinary (b c p q l μ : ℂ) :=
  c-U₀ b p q l ≠ 0 ∨ rTest b c p q l μ ≠ 0

lemma raise (ho : Ordinary b c p q l μ) : ∃ i k, M.f = raised E b p q i k := by
  rcases ho with hu|hr
  · exact raise_main D hu (M.red.main_row J₀)
  exact raise_second D hr (M.red.second_row D J₀ M.rel)


lemma grid {i k : A h 0} (he : M.f = raised E b p q i k) :
    Grid E b c p q (alpha b c p q l μ) (U₀ b p q l) (T₀ b c p q l)
      (rTest b c p q l μ) (sTest b c p q l μ) M.H i k M.j M.t := by
  have hm := M.red.main_row J₀
  have hs := M.red.second_row D J₀ M.rel
  rw [he] at hm hs
  exact ⟨main_raised D hm,second_raised D hs,M.mod_last⟩

lemma side_direct (hu : U₀ b p q l = c) (hr : rTest b c p q l μ = 0) :
    c • M.f = -T₀ b c p q l • M.H ∧
    Side E b c p q (alpha b c p q l μ) (sTest b c p q l μ) M.H M.j M.t := by
  have hm := M.red.main_row J₀
  have hs := M.red.second_row D J₀ M.rel
  rw [hu] at hm
  rw [hr] at hs
  exact ⟨main_simple D hm,second_simple D hs,M.mod_last⟩

lemma side_grid (ho : Ordinary b c p q l μ) (hu : Usable b c p q l)
    (ht : T₀ b c p q l = 0) :
    M.f = 0 ∧ Side E b c p q (alpha b c p q l μ) (sTest b c p q l μ) M.H M.j M.t := by
  obtain ⟨i,k,he⟩ := M.raise D J₀ ho
  obtain ⟨hi,hk,hg⟩ := side_forms D (M.grid D J₀ he) ht (hu.resolve_right (not_not.mpr ht))
  refine ⟨?_,hg⟩
  rw [he,hi,hk,raised,map_zero,map_zero,neg_zero,add_zero]

end Data

lemma test_ne (D : Chart h z E b c p q) (J₀ : Choice b p q l μ)
    (ha : alpha b c p q l μ = 0) (hr : rTest b c p q l μ = 0) :
    sTest b c p q l μ ≠ 0 := coeff_ne D J₀.nonzero J₀.mu ha hr

abbrev Full (b c p q l μ : ℂ) := Data.Ordinary b c p q l μ ∧ T₀ b c p q l ≠ 0

structure GridLift (h : TwoQuditOp 3) (E : Axes z) (b c p q l μ : ℂ) (Z : A h 4) where
  d : Data h E b c p q l μ Z
  i : A h 0
  k : A h 0
  shape : d.f = raised E b p q i k

namespace GridLift
variable (D : Chart h z E b c p q) (J₀ : Choice b p q l μ)

lemma cover (D : Chart h z E b c p q) (J₀ : Choice b p q l μ)
    (hf : Full b c p q l μ) (he : pre (letter E p l μ) Z = 0) :
    Nonempty (GridLift h E b c p q l μ Z) := by
  obtain ⟨M⟩ := Data.get D J₀ he
  obtain ⟨i,k,hk⟩ := M.raise D J₀ hf.1
  exact ⟨⟨M,i,k,hk⟩⟩

variable (G : GridLift h E b c p q l μ Z) (G' : GridLift h E b c p q l μ Z')

lemma f_zero (x y : ℂ) (hi : x • G.i + y • G'.i = 0) (hk : x • G.k + y • G'.k = 0) :
    x • G.d.f + y • G'.d.f = 0 := by
  have h₁ := congrArg (pre (W E b)) hi
  have h₂ := congrArg (pre (P' E b p q)) hk
  simp only [map_add,map_smul,map_zero] at h₁ h₂
  rw [G.shape,G'.shape,raised,raised]
  linear_combination (norm := module) h₂ - h₁

include D J₀

lemma detect {w : Bool}
    (P : Pivot (h := h) E b c p q (alpha b c p q l μ) (U₀ b p q l) (T₀ b c p q l)
      (rTest b c p q l μ) (sTest b c p q l μ) w)
    (x y : ℂ) (he : x • select w G.i G.k + y • select w G'.i G'.k = 0) :
    x • Z + y • Z' = 0 := by
  have h₁ := G.d.grid D J₀ G.shape
  have h₂ := G'.d.grid D J₀ G'.shape
  obtain ⟨hi,hk,hh⟩ := P (h₁.combo h₂ x y) ((select_combo _ _ _ _ _ _ _).trans he)
  exact G.d.combo_zero G'.d J₀ x y (G.f_zero G' x y hi hk) hh

end GridLift

lemma four_grid (D : Chart h z E b c p q) (J₀ : Choice b p q l μ)
    (hf : Full b c p q l μ) : nullity h (letter E p l μ) 4 ≤ 1 := by
  obtain ⟨w,hw⟩ := Grid.detect (u₀ := U₀ b p q l) D hf.2 (test_ne D J₀)
  apply rank_of_witnesses (S := GridLift h E b c p q l μ) (fun G => select w G.i G.k)
  · exact fun _ he => GridLift.cover D J₀ hf he
  intro Z Z' G G'
  exact GridLift.detect D J₀ G G' hw


structure SideLift (h : TwoQuditOp 3) (E : Axes z) (b c p q l μ : ℂ) (Z : A h 4) where
  d : Data h E b c p q l μ Z
  v : A h 0
  relation : c • d.f = -T₀ b c p q l • d.H
  system : Side E b c p q (alpha b c p q l μ) (sTest b c p q l μ) d.H d.j d.t
  chosen : Chosen z (alpha b c p q l μ) (sTest b c p q l μ) d.H d.t v
  vanish : sTest b c p q l μ = 0 → alpha b c p q l μ = 0 → d.H = 0

namespace SideLift
variable (D : Chart h z E b c p q) (J₀ : Choice b p q l μ)
  (M : Data h E b c p q l μ Z)
include D J₀

lemma direct (hu : U₀ b p q l = c) (hr : rTest b c p q l μ = 0)
    (M : Data h E b c p q l μ Z) : Nonempty (SideLift h E b c p q l μ Z) := by
  obtain ⟨hh,L⟩ := M.side_direct D J₀ hu hr
  obtain ⟨v,hv⟩ := L.pick D
  exact ⟨⟨M,v,hh,L,hv,fun hs ha => (test_ne D J₀ ha hr hs).elim⟩⟩

lemma from_grid (ho : Data.Ordinary b c p q l μ) (hu : Usable b c p q l)
    (ht : T₀ b c p q l = 0) (M : Data h E b c p q l μ Z) :
    Nonempty (SideLift h E b c p q l μ Z) := by
  obtain ⟨hf,L⟩ := M.side_grid D J₀ ho hu ht
  obtain ⟨v,hv⟩ := L.pick D
  refine ⟨⟨M,v,?_,L,hv,?_⟩⟩
  · rw [ht,hf,neg_zero,zero_smul,smul_zero]
  intro hs ha
  obtain ⟨hj,hm⟩ := L.when_zero D hs
  exact M.exceptional D J₀ ha hj hm hf

lemma cover (hu : Usable b c p q l) (hf : ¬ Full b c p q l μ)
    (he : pre (letter E p l μ) Z = 0) : Nonempty (SideLift h E b c p q l μ Z) := by
  obtain ⟨N⟩ := Data.get D J₀ he
  by_cases ho : Data.Ordinary b c p q l μ
  · exact from_grid D J₀ ho hu (not_not.mp (fun ht => hf ⟨ho,ht⟩)) N
  unfold Data.Ordinary at ho
  push Not at ho
  exact direct D J₀ (sub_eq_zero.mp ho.1).symm ho.2 N

variable (L : SideLift h E b c p q l μ Z) (L' : SideLift h E b c p q l μ Z')

omit J₀ in
lemma H_zero (x y : ℂ) (he : x • L.v + y • L'.v = 0) :
    x • L.d.H + y • L'.d.H = 0 := by
  apply (L.chosen.combo L'.chosen x y).detect D (L.system.combo L'.system x y) _ he
  intro hs ha _ _
  rw [L.vanish hs ha,L'.vanish hs ha,smul_zero,smul_zero,add_zero]

lemma detect (x y : ℂ) (he : x • L.v + y • L'.v = 0) : x • Z + y • Z' = 0 := by
  have hh := L.H_zero D L' x y he
  apply L.d.combo_zero L'.d J₀ x y _ hh
  apply Mixed.cancel D.nc
  rw [smul_add,smul_comm c x,smul_comm c y,L.relation,L'.relation]
  linear_combination (norm := module) -T₀ b c p q l • hh

end SideLift

lemma four_side (D : Chart h z E b c p q) (J₀ : Choice b p q l μ)
    (hu : Usable b c p q l) (hf : ¬ Full b c p q l μ) :
    nullity h (letter E p l μ) 4 ≤ 1 := by
  apply rank_of_witnesses (S := SideLift h E b c p q l μ) (fun L => L.v)
  · exact fun _ he => SideLift.cover D J₀ hu hf he
  intro Z Z' L L'
  exact SideLift.detect D J₀ L L'

theorem at_four (D : Chart h z E b c p q) (J₀ : Choice b p q l μ)
    (hu : Usable b c p q l) : nullity h (letter E p l μ) 4 ≤ 1 := by
  by_cases hf : Full b c p q l μ
  · exact four_grid D J₀ hf
  exact four_side D J₀ hu hf

lemma at_letter (D : Chart h z E b c p q) (J₀ : Choice b p q l μ)
    (hu : Usable b c p q l) : Estimate h (letter E p l μ) :=
  ⟨zero_pre (injective_three D J₀),at_four D J₀ hu⟩

lemma at_y (D : Chart h z E b c p q) (hu : Usable b c p q p) : Estimate h E.y := by
  have he := at_letter D (test_y D) hu
  rwa [letter_y] at he

lemma at_W (D : Chart h z E b c p q) (hq : q ≠ 1) (hu : Usable b c p q (p-1)) :
    Estimate h (W E b) := by
  have he := at_letter D (test_W D hq) hu
  rwa [letter_W] at he

theorem compute (h : TwoQuditOp 3) : Compute h := by
  intro z E b c p q D hq hy hw
  exact ⟨at_y D hy,at_W D hq hw⟩

lemma in_direction (D : Chart h z E b c p q) (hq : q ≠ 1) (he : revCost b c q ≠ 0) :
    count h z 5 = 8 ∧ count h z 6 ≤ 6 ∧ hilb h 6 ≤ 14 := by
  have hh := compute h D hq (estimate_y D he) (estimate_W D hq he)
  exact hilbert_six D D.dimensions.2.2 hh.1 hh.2

end Kernel

namespace Chart

variable {E : Axes z} {b c p q : ℂ} (D : Chart h z E b c p q)
include D

/-- The degree-six bound is independent of the orientation of
the end test. -/
theorem six_bound (hf : IsFF1DOpenQ h 14) : hilb h 6 ≤ 14 :=
  Kernel.choose_direction D hf (Kernel.compute _) (Kernel.compute _)

lemma both_vanish (hf : IsFF1DOpenQ h 14) :
    dim h 6 = 0 ∧ dim (revOp h) 6 = 0 := by
  obtain ⟨_,_,_,_,_,D'⟩ := D.reverse hf
  exact ⟨D.dimensions.2.1,D'.dimensions.2.1⟩

lemma six_data (hf : IsFF1DOpenQ h 14) :
    hilb h 5 = 16 ∧ hilb h 6 ≤ 14 ∧ dim h 6 = 0 ∧ dim (revOp h) 6 = 0 :=
  ⟨D.dimensions.2.2,D.six_bound hf,D.both_vanish hf⟩

end Chart
end Twin

namespace Twin

lemma KillsAt.ray_ne {n : ℕ} (hk : KillsAt h u v n) : v ≠ 0 := by
  obtain ⟨l,_,hv,_⟩ := hk
  exact fun he => hv (by rw [he,map_zero])

lemma KillsAt.unscale {n : ℕ} {p : ℂ} (hk : KillsAt h (p • u) v n) (hp : p ≠ 0) :
    KillsAt h u v n := by
  obtain ⟨l,hu,hv,hd⟩ := hk
  rw [map_smul,smul_eq_mul] at hu
  exact ⟨l,(mul_eq_zero.mp hu).resolve_left hp,hv,hd⟩

lemma KillsAt.later (hk : KillsAt h u v n) (hn : 2 ≤ n) (hl : n ≤ m) :
    KillsAt h u v m := by
  obtain ⟨l,hu,hv,hd⟩ := hk
  exact ⟨l,hu,hv,D_vanish_of_le h hn hl hd⟩

def Fixed (h : TwoQuditOp 3) (u : V) (n : ℕ) := ∃ l, ev l u = 0 ∧ D h n l = ⊥

lemma KillsAt.fixed (hk : KillsAt h u v n) : Fixed h u n := by
  obtain ⟨l,hu,_,hd⟩ := hk
  exact ⟨l,hu,hd⟩

lemma Fixed.later (hk : Fixed h u n) (hn : 2 ≤ n) (hl : n ≤ m) : Fixed h u m := by
  obtain ⟨l,hu,hd⟩ := hk
  exact ⟨l,hu,D_vanish_of_le h hn hl hd⟩

namespace Chart
variable {E : Axes z} {b c p q : ℂ} (D : Chart h z E b c p q)
include D

/-- The first endpoint is distinguished in the third alternative
because we will need its nonzero evaluation on Q. -/
theorem pencils (hf : IsFF1DOpenQ h 14) :
    Fixed h E.b 6 ∨ Fixed (revOp h) E.a 6 ∨
    (KillsAt h E.b (Q E b p q) 7 ∧ Fixed (revOp h) E.a 7) := by
  obtain ⟨F,_,hb,_,_,D'⟩ := D.reverse hf
  by_cases he : revCost b c q = 0
  · exact Or.inl (((D.pencil (D.not_simultaneous he)).2 he).fixed)
  have hr := D'.pencil (D.cost_iff.not.mpr he)
  by_cases hc : edgeCost b c p q = 0
  · have ht := D'.cost_iff
    rw [D.turn_b,D.turn_c,D.turn_q] at ht
    have hh := hr.2 (ht.mp hc)
    rw [hb] at hh
    exact Or.inr (Or.inl (hh.unscale D.np).fixed)
  have hh := hr.1
  rw [hb] at hh
  exact Or.inr (Or.inr ⟨(D.pencil hc).1,(hh.unscale D.np).fixed⟩)

lemma at_seven (hf : IsFF1DOpenQ h 14) : Fixed h E.b 7 ∨ Fixed (revOp h) E.a 7 := by
  rcases D.pencils hf with hx|hy|⟨hx,_⟩
  · exact Or.inl (hx.later (by decide) (by decide))
  · exact Or.inr (hy.later (by decide) (by decide))
  exact Or.inl hx.fixed

end Chart
end Twin

namespace Twin

lemma Fixed.right {n : ℕ} (hk : Fixed (revOp h) u (n+1)) :
    ∃ r, ev r u = 0 ∧ Function.Injective (rightCut h n r) := by
  obtain ⟨r,hu,hd⟩ := hk
  exact ⟨r,hu,right_injective.mpr hd⟩

lemma jump_reverse (h : TwoQuditOp 3) (n : ℕ) : Jump (revOp h) n ↔ Jump h n := by
  rw [Jump,Jump,diff_reverse,diff_reverse]

end Twin

end
end G10
end QR3
end PU2
