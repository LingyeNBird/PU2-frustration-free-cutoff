module

public import PU2.QutritRank3G10BothSecantProjective
public import PU2.QutritRank3G10BothSecantReverse

@[expose] public section


/-!
# First-bond lifting and the exceptional two-site extension

A normalized frame lets us work with the three first contractions
instead of basis-indexed arrays. The two-letter extension (74) is
scaled by t to clear its denominator. A second state in the same
degree records the correction on the a ray, so the iteration also
works at length one.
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

open Head

def bundle (E : Axes z) (A B C : GS h n) :=
  place E.b A + place E.a B + place E.d C

lemma bundle_val (E : Axes z) (A B C : GS h n) (x : V) :
    read h n x (bundle E A B C) = ev x E.b • A + ev x E.a • B + ev x E.d • C := by
  rw [bundle,map_add,map_add,read_place,read_place,read_place]

lemma bundle_x (E : Axes z) (A B C : GS h n) : read h n E.x (bundle E A B C) = A := by
  rw [bundle_val,E.xb,E.xa,E.xd,one_smul,zero_smul,zero_smul,add_zero,add_zero]

lemma bundle_y (E : Axes z) (A B C : GS h n) : read h n E.y (bundle E A B C) = B := by
  rw [bundle_val,E.yb,E.ya,E.yd,one_smul,zero_smul,zero_smul,zero_add,add_zero]

lemma bundle_z (E : Axes z) (A B C : GS h n) : read h n z (bundle E A B C) = C := by
  rw [bundle_val,E.zb,E.za,E.zd,one_smul,zero_smul,zero_smul,zero_add,zero_add]

lemma cut_W (A : GS h (n+1)) (E : Axes z) (b : ℂ) :
    cut h n (W E b) A = cut h n E.y A - cut h n E.x A - b • cut h n z A := by
  change headCut A (W E b) = _
  rw [W,map_sub,map_sub,map_smul]
  rfl

lemma cut_small (A : GS h (n+1)) (E : Axes z) (p : ℂ) :
    cut h n (smallW E p) A = cut h n E.y A - cut h n z A - p • cut h n E.x A := by
  change headCut A (smallW E p) = _
  rw [smallW,map_sub,map_sub,map_smul]
  rfl

lemma cut_lam (A : GS h (n+1)) (E : Axes z) (p q : ℂ) :
    cut h n (lam E p q) A = p • cut h n E.x A + q • cut h n z A := by
  change headCut A (lam E p q) = _
  rw [lam,map_add,map_smul,map_smul]
  rfl

lemma cut_X (A : GS h (n+1)) (E : Axes z) (c : ℂ) :
    cut h n (X E c) A = cut h n E.x A + c • cut h n z A := by
  change headCut A (X E c) = _
  rw [X,map_add,map_smul]
  rfl

lemma bond_rel (F : Family h (n+1)) (u v w x : V) (c : ℂ) :
    bond h n (tensorVecQ u v - c • tensorVecQ w x) F =
      cut h n v (read h (n+1) u F) - c • cut h n x (read h (n+1) w F) := by
  rw [← bond_tensor,← bond_tensor]
  apply Subtype.ext
  funext t
  simp only [Submodule.coe_sub,Submodule.coe_smul_of_tower,Pi.sub_apply,Pi.smul_apply,bond_eval,
    sub_dotProduct,smul_dotProduct,smul_eq_mul]

lemma read_small (F : Family h n) (E : Axes z) (p : ℂ) :
    read h n (smallW E p) F = read h n E.y F - read h n z F - p • read h n E.x F := by
  apply Subtype.ext
  funext i
  simp only [smallW,read_eval,Submodule.coe_sub,Submodule.coe_smul_of_tower,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

structure Slots (E : Axes z) (b c p q : ℂ) (F G H : GS h (n+1)) : Prop where
  zz : cut h n z H = 0
  xw : cut h n (W E b) F = c • cut h n E.x H
  wy : cut h n E.y (G - H - p • F) = σ b p q • cut h n z F

namespace Chart
variable (D : Chart h z E b c p q)
include D

lemma relations : QR3.Table h z (Twin.R₁ E b c) (Twin.R₂ E b p q) := by
  have he := D.law.table.shear p (one_ne_zero : (1 : ℂ) ≠ 0)
  rwa [rule_one,rule_two,one_smul,add_sub_cancel_right] at he

lemma front_iff (F : Family h (n+1)) :
    F ∈ LinearMap.range (pieces h (n+1)) ↔
      Slots E b c p q (read h (n+1) E.x F) (read h (n+1) E.y F) (read h (n+1) z F) := by
  rw [range_pieces D.relations,Submodule.mem_inf,LinearMap.mem_ker,both_apply,
    Twin.R₁,Twin.R₂,bond_rel,bond_rel,read_small,Prod.ext_iff]
  change (read h _ z F ∈ QBoundary.D h (n+1) z ∧ _ - _ = 0 ∧ _ - _ = 0) ↔ _
  rw [D_succ,LinearMap.mem_ker,sub_eq_zero,sub_eq_zero]
  exact ⟨fun hh => ⟨hh.1,hh.2.1,hh.2.2⟩,fun hh => ⟨hh.zz,hh.xw,hh.wy⟩⟩

lemma slots (Φ : GS h (n+2)) :
    Slots E b c p q (cut h (n+1) E.x Φ) (cut h (n+1) E.y Φ) (cut h (n+1) z Φ) := by
  simp only [← read_pieces]
  exact (D.front_iff _).mp ⟨_,rfl⟩

lemma produce {F G H : GS h (n+1)} (hh : Slots E b c p q F G H) :
    ∃ Φ : GS h (n+2), cut h (n+1) E.x Φ = F ∧ cut h (n+1) E.y Φ = G ∧
      cut h (n+1) z Φ = H := by
  have he : bundle E F G H ∈ LinearMap.range (pieces h (n+1)) := by
    rw [D.front_iff,bundle_x,bundle_y,bundle_z]
    exact hh
  obtain ⟨Φ,hΦ⟩ := he
  exact ⟨Φ,by rw [← read_pieces,hΦ,bundle_x],by rw [← read_pieces,hΦ,bundle_y],
    by rw [← read_pieces,hΦ,bundle_z]⟩

lemma prepend_a {F : GS h (n+1)} (he : cut h n E.y F = 0) :
    ∃ Φ : GS h (n+2), cut h (n+1) E.x Φ = 0 ∧ cut h (n+1) E.y Φ = F ∧
      cut h (n+1) z Φ = 0 := by
  apply D.produce
  constructor <;> simp [he]

end Chart

lemma one_site (h : TwoQuditOp 3) (v : V) :
    ∃ Φ : GS h 1, ∀ u, cut h 0 u Φ = (⟨fun _ => ev u v,fun i => Fin.elim0 i⟩ : GS h 0) := by
  let Φ : GS h 1 := ⟨fun s => v (s 0),fun _ hi => by omega⟩
  refine ⟨Φ,?_⟩
  intro u
  apply Subtype.ext
  funext s
  rw [cut_apply]
  simp [Φ,ev_apply]

structure Live (E : Axes z) (b p q : ℂ) (F T : GS h (n+1)) : Prop where
  nz : F ≠ 0
  plane : cut h n (W E b) F = 0
  tx : cut h n E.x T = 0
  ty : cut h n E.y T = cut h n (lam E p q) F
  tz : cut h n z T = 0

namespace Chart
variable (D : Chart h z E b c p q)
include D

lemma live_one : ∃ F T : GS h 1, Live E b p q F T := by
  obtain ⟨Φ,hΦ⟩ := one_site h (Q E b p q)
  have hz : cut h 0 (W E b) Φ = 0 := by
    apply Subtype.ext
    rw [hΦ]
    funext t
    exact wQ E b p q
  have hl : cut h 0 (lam E p q) Φ = 0 := by
    apply Subtype.ext
    rw [hΦ]
    funext t
    exact lamQ E b p q
  have hn : Φ ≠ 0 := by
    intro he
    have hh := congrArg (fun F : GS h 0 => F.val ![]) (hΦ z)
    rw [he,map_zero] at hh
    exact D.np ((E.point_z _ _ _).symm.trans hh.symm)
  exact ⟨Φ,0,hn,hz,map_zero _,(map_zero _).trans hl.symm,map_zero _⟩

omit D in
lemma corrected {F T : GS h (n+1)} (H : Live E b p q F T) :
    Slots E b c p q F 0 (-T) ∧ Slots E b c p q F T 0 := by
  have hy : cut h n E.y F = cut h n E.x F + b • cut h n z F := by
    have he := H.plane
    rw [cut_W,sub_eq_zero,sub_eq_iff_eq_add] at he
    exact he.trans (add_comm _ _)
  have ht : cut h n E.y T - p • cut h n E.y F = σ b p q • cut h n z F := by
    rw [H.ty,cut_lam,hy,σ]
    module
  constructor
  · exact ⟨by rw [map_neg,H.tz,neg_zero],by rw [H.plane,map_neg,H.tx,neg_zero,smul_zero],
      by rw [zero_sub,neg_neg,map_sub,map_smul,ht]⟩
  exact ⟨map_zero _,by rw [H.plane,map_zero,smul_zero],by rw [sub_zero,map_sub,map_smul,ht]⟩


end Chart

namespace Exceptional
variable {t : ℂ} (J : Exceptional b c p q t)
include J

lemma lift_slots {F T : GS h (n+1)} {A B : GS h (n+2)}
    (ax : cut h _ E.x A = F) (ay : cut h _ E.y A = 0) (az : cut h _ z A = -T)
    (bx : cut h _ E.x B = F) (by' : cut h _ E.y B = T) (bz : cut h _ z B = 0) :
    Slots E b c p q (t • A - q • B) (t • A - σ b p q • B) (p • B) := by
  constructor
  · rw [map_smul,bz,smul_zero]
  · rw [map_sub,map_smul,map_smul,cut_W,cut_W,ax,ay,az,bx,by',bz,map_smul,bx]
    have hx := congrArg (fun i : ℂ => i • F) J.diag
    have hy := congrArg (fun i : ℂ => i • T) J.ratio
    linear_combination (norm := module) hy - hx
  simp only [map_sub,map_smul,ay,by',az,bz]
  have ht := congrArg (fun i : ℂ => i • T) J.cost
  unfold σ K at ht
  unfold σ
  linear_combination (norm := module) ht

omit J in
lemma left {A B : GS h (n+2)} {Φ : GS h (n+3)}
    (hx : cut h _ E.x Φ = t • A - q • B)
    (hy : cut h _ E.y Φ = t • A - σ b p q • B)
    (hz : cut h _ z Φ = p • B) :
    cut h (n+2) (W E b) Φ = 0 ∧ cut h (n+2) (lam E p q) Φ = (p*t) • A := by
  rw [cut_W,cut_lam,hx,hy,hz,σ]
  constructor <;> module

end Exceptional

namespace Chart
variable (D : Chart h z E b c p q) {t : ℂ}
include D

lemma advance (J : Exceptional b c p q t) {F T : GS h (n+1)} (H : Live E b p q F T) :
    ∃ F' T' : GS h (n+3), Live E b p q F' T' := by
  obtain ⟨h₁,h₂⟩ := corrected H
  obtain ⟨A,ax,ay,az⟩ := D.produce h₁
  obtain ⟨B,bx,by',bz⟩ := D.produce h₂
  obtain ⟨Φ,hx,hy,hz⟩ := D.produce (J.lift_slots ax ay az bx by' bz)
  obtain ⟨hw,hl⟩ := Exceptional.left hx hy hz
  have hn : Φ ≠ 0 := by
    intro he
    rw [he,map_zero] at hz
    have hh := (smul_eq_zero.mp hz.symm).resolve_left D.np
    exact H.nz (by rw [← bx,hh,map_zero])
  have hu : cut h (n+1) E.y (cut h (n+2) (lam E p q) Φ) = 0 := by
    rw [hl,map_smul,ay,smul_zero]
  obtain ⟨Ψ,h₁,h₂,h₃⟩ := D.prepend_a hu
  exact ⟨Φ,Ψ,hn,hw,h₁,h₂,h₃⟩

lemma live (J : Exceptional b c p q t) (n : ℕ) :
    ∃ F T : GS h (2*n+1), Live E b p q F T := by
  induction n with
  | zero => exact D.live_one
  | succ n ih =>
    obtain ⟨F,T,H⟩ := ih
    rw [show 2*(n+1) = 2*n+2 by omega]
    exact D.advance J H

theorem exception (J : Exceptional b c p q t) : False := by
  apply D.sq.base.finite
  intro n
  obtain ⟨F,T,H⟩ := D.live J n
  exact isFF1DOpenQ_mono (by omega : n ≤ 2*n+1)
    ⟨F.val,fun he => H.nz (Subtype.ext he),F.property⟩

theorem not_simultaneous (he : revCost b c q = 0) : edgeCost b c p q ≠ 0 :=
  fun hh => D.exception (D.exceptional he hh)

lemma cost_cases : edgeCost b c p q ≠ 0 ∨ revCost b c q ≠ 0 := by
  by_cases he : revCost b c q = 0
  · exact Or.inl (D.not_simultaneous he)
  exact Or.inr he

lemma point_nonzero (he : revCost b c q = 0) : pointCost b p q ≠ 0 := by
  intro hh
  have ht := cost_eq he p
  rw [hh,mul_zero] at ht
  exact mul_ne_zero (sub_ne_zero.mpr (D.different he).2) (D.not_simultaneous he) ht

lemma choose_bound (hf : IsFF1DOpenQ h 14) :
    (q ≠ 1 ∧ revCost b c q ≠ 0) ∨
      (revQ b c p q ≠ 1 ∧ revCost (revB b c p q) (revC b c p q) (revQ b c p q) ≠ 0) := by
  obtain ⟨F,_,_,_,_,D'⟩ := D.reverse hf
  have hh : edgeCost b c p q = 0 ↔
      revCost (revB b c p q) (revC b c p q) (revQ b c p q) = 0 := by
    have ht := D'.cost_iff
    rwa [D.turn_b,D.turn_c,D.turn_q] at ht
  by_cases hq : q = 1
  · exact Or.inr ⟨(D.q_one hq).1,hh.not.mp (D.q_one hq).2⟩
  by_cases he : revCost b c q = 0
  · have hq' : revQ b c p q ≠ 1 := by
      intro hy
      exact (D'.q_one hy).2 (D.cost_iff.mpr he)
    exact Or.inr ⟨hq',hh.not.mp (D.not_simultaneous he)⟩
  exact Or.inl ⟨hq,he⟩

lemma choose_pencil :
    edgeCost b c p q ≠ 0 ∨ edgeCost (revB b c p q) (revC b c p q) p (revQ b c p q) ≠ 0 :=
  D.cost_cases.imp_right D.cost_iff.not.mpr

end Chart
end Twin


namespace Twin.Chart
variable {E : Axes z} {b c p q : ℂ} (D : Chart h z E b c p q)
include D

lemma terminal_zero {Φ : GS h (n+2)} (hm : Φ ∈ fiber h (n+2) (Q E b p q)) : Φ = 0 := by
  have hs : succ h (Q E b p q) = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hu
    exact of_not_not fun hn => D.terminal ⟨u,hn,hu⟩
  have ht : ¬ Branches h (Q E b p q) := by rw [Branches,hs,finrank_bot]; decide
  by_contra hn
  obtain ⟨u,hu,he,_⟩ := forced_step hn D.nQ hm ht
  exact D.terminal ⟨u,hu,he⟩

lemma detect_Q {Φ : GS h (n+2)} (hw : cut h (n+1) (W E b) Φ = 0)
    (hl : cut h (n+1) (lam E p q) Φ = 0) : Φ = 0 := by
  apply D.terminal_zero
  apply mem_first.mpr
  intro t
  exact D.point_eq ((mem_D_iff _ _ _ _).mp (LinearMap.mem_ker.mpr hw) t)
    ((mem_D_iff _ _ _ _).mp (LinearMap.mem_ker.mpr hl) t)

lemma rank_pair (n : ℕ) :
    Function.Injective ((cut h (n+1) (W E b)).prod (cut h (n+1) (lam E p q))) := by
  rw [injective_iff_map_eq_zero]
  intro Φ he
  exact D.detect_Q (congrArg Prod.fst he) (congrArg Prod.snd he)

lemma at_pair :
    Function.Bijective ((cut h 1 (W E b)).prod (cut h 1 (lam E p q))) := by
  have hd : finrank ℂ (GS h 2) = finrank ℂ (GS h 1 × GS h 1) := by
    rw [Module.finrank_prod,QCert.degree_one]
    exact D.sq.g2
  exact ⟨D.rank_pair 0,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp
    (D.rank_pair 0)⟩

lemma simple_end {Φ : GS h (n+3)} (he : Φ ∈ fiber h (n+3) E.b) : Φ = 0 := by
  have ht : ¬ Branches h E.b := fun hh => ne_ray_of_li E.phys.ab (D.unique_branch E.nb hh)
  by_contra hn
  obtain ⟨v,hv,hv',Ψ,hΨ,hf⟩ := forced_step hn E.nb he ht
  have hh : v ∈ succ h E.b := hv'
  rw [D.only_Q] at hh
  rw [fiber,ray_of_mem hv hh] at hf
  exact hΨ (D.terminal_zero hf)

end Twin.Chart


namespace Twin
lemma slots_binary {E : Axes z} {b c p q : ℂ} {F G : GS h (n+1)} :
    Slots E b c p q F G 0 ↔ cut h n (W E b) F = 0 ∧
      cut h n E.y (G-p • F) = σ b p q • cut h n z F := by
  constructor
  · intro H
    exact ⟨by simpa using H.xw,by simpa using H.wy⟩
  rintro ⟨h₁,h₂⟩
  exact ⟨map_zero _,by simpa using h₁,by simpa using h₂⟩
end Twin

end
end G10
end QR3
end PU2
