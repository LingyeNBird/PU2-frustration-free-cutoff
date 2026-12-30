module

public import PU2.QutritRank3G10BothKernelsReduction
public import PU2.QutritRank3G10BothKernelsCount

@[expose] public section


/-!
# A single scalar coordinate in the reduced letter system

The last row is used modulo z. The two other rows are exact
equalities in degree one. We work with arbitrary scalars for
their coefficients, so the pivot choices below do not depend
on a particular choice of lifted kernel element.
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
namespace Kernel
variable {E : Axes z} {b c p q r s i j a d l m₀ : ℂ}

variable {u₀ t₀ r₀ s₀ : ℂ} {H : A h 1} {i₁ k₁ j₁ t₁ : A h 0}

def ModRow (E : Axes z) (b c p q a : ℂ) (H : A h 1) (j t : A h 0) :=
  ModZ z ((σ b p q*a) • H - D₀ b c p q • pre (W E b) j -
    (p-1) • pre E.y (c • j + (1-q) • t))

def δ (b p : ℂ) := (1-b)/(p-1)

lemma delta_ne (D : Chart h z E b c p q) : δ b p ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr D.tilt.symm) (sub_ne_zero.mpr D.gap)

lemma mod_WY {I J : A h 0} (he : ModZ z (pre (W E b) I + pre E.y J)) :
    I = 0 ∧ J = 0 := by
  have hh : ModZ z (pre E.x (-I) + pre E.y (I+J)) := by
    convert he.add (mod_pre z (b • I)) using 1
    rw [pre_W,map_neg,map_add,map_smul]
    module
  obtain ⟨hi,hj⟩ := mod_letters hh
  rw [neg_eq_zero] at hi
  rw [hi,zero_add] at hj
  exact ⟨hi,hj⟩

lemma ModRow.scalar_zero (D : Chart h z E b c p q)
    (hm : ModRow E b c p q a H j₁ 0)
    (hs : s ≠ 0) (J : A h 0) (he : s • H = pre (W E b) J) : j₁ = 0 := by
  unfold ModRow at hm
  have hh : ModZ z (pre (W E b) ((σ b p q*a) • J - (s*D₀ b c p q) • j₁) +
      pre E.y ((-s*(p-1)*c) • j₁)) := by
    convert hm.smul s using 1
    simp only [map_smul,map_sub,smul_zero,add_zero]
    linear_combination (norm := module) -(σ b p q*a) • he
  exact Mixed.cancel (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hs)
    (sub_ne_zero.mpr D.gap)) D.nc) (mod_WY hh).2

lemma ModRow.in_z (D : Chart h z E b c p q)
    (hm : ModRow E b c p q a H 0 0) (ha : a ≠ 0) : ModZ z H := by
  unfold ModRow at hm
  simp only [map_zero,smul_zero,add_zero,sub_zero] at hm
  exact hm.unscale (mul_ne_zero D.sig ha)

lemma row_zero : firstRow E b p q (0 : A h n) 0 = 0 := by
  rw [firstRow,map_zero,map_zero,neg_zero,add_zero]

lemma row_eq (j : A h n) : firstRow E b p q j 0 = -pre (W E b) j := by
  rw [firstRow,map_zero,add_zero]

lemma row_coords (D : Chart h z E b c p q)
    (he : r • firstRow E b p q j₁ t₁ + pre E.y i₁ = 0) (hr : r ≠ 0) :
    j₁ = 0 ∧ t₁ = 0 ∧ i₁ = 0 := by
  have hh := basis_cancel D (F := -r • j₁) (G := r • t₁) (H := i₁)
    (by rw [map_smul,map_smul]; rw [firstRow] at he; linear_combination (norm := module) he)
  exact ⟨Mixed.cancel (neg_ne_zero.mpr hr) hh.1,Mixed.cancel hr hh.2.1,hh.2.2⟩

structure Side (E : Axes z) (b c p q a s : ℂ) (H : A h 1) (j t : A h 0) : Prop where
  row : s • H = δ b p • firstRow E b p q j t + c • pre E.y t
  last : ModRow E b c p q a H j t

namespace Side
variable (D : Chart h z E b c p q) (L : Side E b c p q a s H j₁ t₁)
include D L

lemma when_zero (hs : s = 0) : j₁ = 0 ∧ t₁ = 0 := by
  have hh := L.row.symm
  rw [hs,zero_smul,← map_smul] at hh
  exact ⟨(row_coords D hh (delta_ne D)).1,(row_coords D hh (delta_ne D)).2.1⟩

lemma detect (hs : s ≠ 0) (ht : t₁ = 0) : H = 0 := by
  subst t₁
  have hh := L.row
  rw [row_eq,map_zero,smul_zero,add_zero,smul_neg,← neg_smul,← map_smul] at hh
  have hj := L.last.scalar_zero D hs _ hh
  rw [hj,smul_zero,map_zero] at hh
  exact Mixed.cancel hs hh

lemma z_form (hs : s = 0) (ha : a ≠ 0) : ModZ z H := by
  obtain ⟨hj,ht⟩ := L.when_zero D hs
  subst j₁ t₁
  exact L.last.in_z D ha

end Side

def cost (u₀ t₀ r₀ s₀ : ℂ) := t₀*r₀+s₀*u₀

structure Grid (E : Axes z) (b c p q a u₀ t₀ r₀ s₀ : ℂ) (H : A h 1)
    (i k j t : A h 0) : Prop where
  main : t₀ • H = -u₀ • firstRow E b p q i k - c • pre E.y k
  other : s₀ • H = r₀ • firstRow E b p q i k +
    δ b p • firstRow E b p q j t + c • pre E.y t
  last : ModRow E b c p q a H j t

namespace Grid
variable (D : Chart h z E b c p q)
  (G : Grid E b c p q a u₀ t₀ r₀ s₀ H i₁ k₁ j₁ t₁)
include D G

lemma eliminate :
    cost u₀ t₀ r₀ s₀ • i₁ + (t₀*δ b p) • j₁ = 0 ∧
    cost u₀ t₀ r₀ s₀ • k₁ + (t₀*δ b p) • t₁ = 0 ∧
    t₀ • t₁ + s₀ • k₁ = 0 := by
  have he := G.main
  have hf := G.other
  unfold firstRow at he hf
  obtain ⟨h₁,h₂,h₃⟩ := basis_cancel D
    (F := -(cost u₀ t₀ r₀ s₀ • i₁ + (t₀*δ b p) • j₁))
    (G := cost u₀ t₀ r₀ s₀ • k₁ + (t₀*δ b p) • t₁)
    (H := c • (t₀ • t₁ + s₀ • k₁)) (by
      simp only [map_neg,map_smul,map_add,cost]
      linear_combination (norm := module) s₀ • he - t₀ • hf)
  exact ⟨neg_eq_zero.mp h₁,h₂,Mixed.cancel D.nc h₃⟩

lemma y_coord (ht : t₀ ≠ 0) (hk : k₁ = 0) : j₁ = 0 ∧ t₁ = 0 := by
  subst k₁
  have hh := (G.eliminate D).2.2
  rw [smul_zero,add_zero] at hh
  have hm := Mixed.cancel ht hh
  subst t₁
  have hf := G.main
  rw [row_eq,map_zero,smul_zero,sub_zero,neg_smul,smul_neg,neg_neg,← map_smul] at hf
  exact ⟨G.last.scalar_zero D ht _ hf,rfl⟩

lemma first_pivot (ht : t₀ ≠ 0) (hcost : cost u₀ t₀ r₀ s₀ ≠ 0) (hk : k₁ = 0) :
    i₁ = 0 := by
  have hh := (G.eliminate D).1
  rw [(G.y_coord D ht hk).1,smul_zero,add_zero] at hh
  exact Mixed.cancel hcost hh

lemma no_cost (ht : t₀ ≠ 0) (hcost : cost u₀ t₀ r₀ s₀ = 0) :
    j₁ = 0 ∧ t₁ = 0 ∧ s₀ • k₁ = 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := G.eliminate D
  rw [hcost,zero_smul,zero_add] at h₁ h₂
  have hδ := mul_ne_zero ht (delta_ne D)
  have hm := Mixed.cancel hδ h₂
  rw [hm,smul_zero,zero_add] at h₃
  exact ⟨Mixed.cancel hδ h₁,hm,h₃⟩


lemma in_z (ht : t₀ ≠ 0) (hcost : cost u₀ t₀ r₀ s₀ = 0)
    (hs : s₀ = 0) (hn : a = 0 → r₀ = 0 → s₀ ≠ 0) : ModZ z H := by
  obtain ⟨hj,hm,_⟩ := G.no_cost D ht hcost
  subst j₁ t₁
  apply G.last.in_z D
  intro ha
  unfold cost at hcost
  rw [hs,zero_mul,add_zero] at hcost
  exact hn ha ((mul_eq_zero.mp hcost).resolve_left ht) hs

omit D in
lemma mod_main (hh : ModZ z H) :
    u₀ • i₁ = 0 ∧ (u₀*(p-1)+c) • k₁ = 0 := by
  have he := hh.smul t₀
  rw [G.main,firstRow,pre_P₀] at he
  have hm : ModZ z (pre (W E b) (u₀ • i₁) + pre E.y (-(u₀*(p-1)+c) • k₁)) := by
    convert he.add (mod_pre z ((u₀*σ b p q) • k₁)) using 1
    simp only [map_smul]
    module
  obtain ⟨hi,hk⟩ := mod_WY hm
  rw [neg_smul,neg_eq_zero] at hk
  exact ⟨hi,hk⟩

omit D in
lemma main_zero (ht : t₀ ≠ 0) (hi : i₁ = 0) (hk : k₁ = 0) : H = 0 := by
  have he := G.main
  rw [hi,hk,row_zero,smul_zero,map_zero,smul_zero,sub_zero] at he
  exact Mixed.cancel ht he

omit D in
lemma side (hi : i₁ = 0) (hk : k₁ = 0) : Side E b c p q a s₀ H j₁ t₁ := by
  have he := G.other
  simp only [hi,hk,row_zero,smul_zero,zero_add] at he
  exact ⟨he,G.last⟩

lemma no_first (ht : t₀ = 0) (hu : u₀ ≠ 0) : i₁ = 0 ∧ k₁ = 0 := by
  have he := G.main.symm
  rw [ht,zero_smul,sub_eq_add_neg,← neg_smul c,← map_smul] at he
  obtain ⟨hi,hk,_⟩ := row_coords D he (neg_ne_zero.mpr hu)
  exact ⟨hi,hk⟩

end Grid

def select (w : Bool) (i k : A h n) := if w then i else k

lemma select_combo (w : Bool) (x y : ℂ) (i k j t : A h n) :
    select w (x • i + y • j) (x • k + y • t) =
      x • select w i k + y • select w j t := by
  cases w <;> rfl

def Pivot (E : Axes z) (b c p q a u₀ t₀ r₀ s₀ : ℂ) (w : Bool) :=
  ∀ {H : A h 1} {i k j t : A h 0},
    Grid E b c p q a u₀ t₀ r₀ s₀ H i k j t →
    select w i k = 0 → i = 0 ∧ k = 0 ∧ H = 0

/-- When the two equations have nonzero determinant, the second
coefficient of the first pair detects every nonzero output.
Otherwise the scalar equations give a pivot independently of
which solution is being considered. -/
theorem Grid.detect (D : Chart h z E b c p q) (ht : t₀ ≠ 0)
    (hn : a = 0 → r₀ = 0 → s₀ ≠ 0) : ∃ w, Pivot (h := h) E b c p q a u₀ t₀ r₀ s₀ w := by
  by_cases hc : cost u₀ t₀ r₀ s₀ = 0
  · by_cases hs : s₀ = 0
    · by_cases hu : u₀ = 0
      · refine ⟨true,?_⟩
        intro H i k j t G hi
        change i = 0 at hi
        have hh := (G.mod_main (G.in_z D ht hc hs hn)).2
        rw [hu,zero_mul,zero_add] at hh
        have hk := Mixed.cancel D.nc hh
        exact ⟨hi,hk,G.main_zero ht hi hk⟩
      refine ⟨false,?_⟩
      intro H i k j t G hk
      change k = 0 at hk
      have hi := Mixed.cancel hu (G.mod_main (G.in_z D ht hc hs hn)).1
      exact ⟨hi,hk,G.main_zero ht hi hk⟩
    refine ⟨true,?_⟩
    intro H i k j t G hi
    change i = 0 at hi
    have hk := Mixed.cancel hs (G.no_cost D ht hc).2.2
    exact ⟨hi,hk,G.main_zero ht hi hk⟩
  refine ⟨false,?_⟩
  intro H i k j t G hk
  change k = 0 at hk
  have hi := G.first_pivot D ht hc hk
  exact ⟨hi,hk,G.main_zero ht hi hk⟩

theorem side_forms (D : Chart h z E b c p q)
    (G : Grid E b c p q a u₀ t₀ r₀ s₀ H i₁ k₁ j₁ t₁)
    (ht : t₀ = 0) (hu : u₀ ≠ 0) :
    i₁ = 0 ∧ k₁ = 0 ∧ Side E b c p q a s₀ H j₁ t₁ := by
  obtain ⟨hi,hk⟩ := G.no_first D ht hu
  exact ⟨hi,hk,G.side hi hk⟩

/-! ## Linear combinations

Only the original lifted equations need to be preserved. The
simple alternatives are determined by scalar conditions and can
therefore be taken after combining two solutions. -/

lemma first_combo (b p q x y : ℂ) (i k j t : A h n) :
    firstRow E b p q (x • i + y • j) (x • k + y • t) =
      x • firstRow E b p q i k + y • firstRow E b p q j t := by
  simp only [firstRow,map_add,map_smul]
  module

lemma ModRow.combo {H' : A h 1} {j' t' : A h 0}
    (G : ModRow E b c p q a H j₁ t₁) (G' : ModRow E b c p q a H' j' t') (x y : ℂ) :
    ModRow E b c p q a (x • H + y • H') (x • j₁ + y • j') (x • t₁ + y • t') := by
  unfold ModRow at G G' ⊢
  convert (G.smul x).add (G'.smul y) using 1
  simp only [map_add,map_smul]
  module

lemma Grid.combo {H' : A h 1} {i' k' j' t' : A h 0}
    (G : Grid E b c p q a u₀ t₀ r₀ s₀ H i₁ k₁ j₁ t₁)
    (G' : Grid E b c p q a u₀ t₀ r₀ s₀ H' i' k' j' t') (x y : ℂ) :
    Grid E b c p q a u₀ t₀ r₀ s₀ (x • H + y • H') (x • i₁ + y • i') (x • k₁ + y • k')
      (x • j₁ + y • j') (x • t₁ + y • t') := by
  refine ⟨?_,?_,G.last.combo G'.last x y⟩
  · rw [first_combo,map_add,map_smul,map_smul]
    linear_combination (norm := module) x • G.main + y • G'.main
  rw [first_combo,first_combo,map_add,map_smul,map_smul]
  linear_combination (norm := module) x • G.other + y • G'.other

lemma Side.combo {H' : A h 1} {j' t' : A h 0}
    (L : Side E b c p q a s H j₁ t₁) (L' : Side E b c p q a s H' j' t') (x y : ℂ) :
    Side E b c p q a s (x • H + y • H') (x • j₁ + y • j') (x • t₁ + y • t') := by
  refine ⟨?_,L.last.combo L'.last x y⟩
  rw [first_combo,map_add,map_smul,map_smul]
  linear_combination (norm := module) x • L.row + y • L'.row

end Kernel
end Twin

namespace Twin.Kernel
variable {E : Axes z} {b c p q a s : ℂ} {H H' : A h 1} {j t j' t' v₀ v₁ : A h 0}

/-- In the special system the pivot is the second free coefficient,
or the coefficient of z if the second equation has zero left side.
When alpha also vanishes the comparison in the original system
will supply the required zero. -/
structure Chosen (z : V) (a s : ℂ) (H : A h 1) (t v : A h 0) : Prop where
  nz : s ≠ 0 → t = v
  at_zero : s = 0 → a ≠ 0 → H = pre z v

lemma Side.pick (D : Chart h z E b c p q)
    (L : Side E b c p q a s H j t) : ∃ v, Chosen z a s H t v := by
  by_cases hs : s = 0
  · by_cases ha : a = 0
    · exact ⟨0,fun hn => (hn hs).elim,fun _ hn => (hn ha).elim⟩
    obtain ⟨v,hv⟩ := mod_iff.mp (L.z_form D hs ha)
    exact ⟨v,fun hn => (hn hs).elim,fun _ _ => hv⟩
  exact ⟨t,fun _ => rfl,fun he => (hs he).elim⟩

lemma Chosen.combo (C : Chosen z a s H t v₀) (C' : Chosen z a s H' t' v₁)
    (x y : ℂ) :
    Chosen z a s (x • H + y • H') (x • t + y • t') (x • v₀ + y • v₁) := by
  constructor
  · intro hs
    rw [C.nz hs,C'.nz hs]
  intro hs ha
  rw [C.at_zero hs ha,C'.at_zero hs ha,map_add,map_smul,map_smul]

lemma Chosen.detect (D : Chart h z E b c p q) (C : Chosen z a s H t v₀)
    (L : Side E b c p q a s H j t)
    (he : s = 0 → a = 0 → j = 0 → t = 0 → H = 0)
    (hv : v₀ = 0) : H = 0 := by
  by_cases hs : s = 0
  · by_cases ha : a = 0
    · obtain ⟨hj,ht⟩ := L.when_zero D hs
      exact he hs ha hj ht
    rw [C.at_zero hs ha,hv,map_zero]
  exact L.detect D hs ((C.nz hs).trans hv)

end Twin.Kernel

namespace Twin.Kernel

lemma select_pair (w : Bool) (i k : A h n) :
    select w i k = 0 ↔ if w then i = 0 else k = 0 := by
  cases w <;> simp [select]

end Twin.Kernel

end
end G10
end QR3
end PU2
