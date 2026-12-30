module

public import PU2.QutritRank3G10BothSecantChart

@[expose] public section


/-!
# Reversing the two-sided normal form

Keep the three changes of scale separate. Reversal interchanges the
two nonsquare relations modulo the square. Verifying this directly
allows the same coordinate arguments to be invoked at either end.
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

variable {F : Axes w} {b' c' q' m t : ℂ}

def R₁ (E : Axes z) (b c : ℂ) := tensorVecQ E.x (W E b) - c • tensorVecQ z E.x
def R₂ (E : Axes z) (b p q : ℂ) :=
  tensorVecQ (smallW E p) E.y - σ b p q • tensorVecQ E.x z

lemma rule_one (E : Axes z) (b c : ℂ) :
    rule E E.x 1 b c = R₁ E b c := by
  simp only [rule,binRow,R₁,W,tensor_sub_right,tensor_scale_right]
  module

lemma rule_two (E : Axes z) (b c p q : ℂ) :
    rule E (E.y-z) p q (p*c) = R₂ E b p q + p • R₁ E b c := by
  simp only [rule,binRow,R₂,smallW,R₁,W,σ,tensor_sub_right,tensor_sub_left,
    tensor_scale_left,tensor_scale_right]
  module

lemma Chart.R₁ (D : Chart h z E b c p q) : Twin.R₁ E b c ∈ rowSpaceQ h := by
  rw [← rule_one]
  exact D.law.table.fst

lemma Chart.R₂ (D : Chart h z E b c p q) : Twin.R₂ E b p q ∈ rowSpaceQ h := by
  have ht := D.law.table.snd
  rw [rule_two] at ht
  exact (Submodule.add_mem_iff_left _ (Submodule.smul_mem _ p D.R₁)).mp ht

lemma toEquation (A : OnlySquare h z) (E : Axes z) (hb : Branches h E.a)
    (h₁ : R₁ E b c ∈ rowSpaceQ h) (h₂ : R₂ E b p q ∈ rowSpaceQ h) :
    Equation h z E b c p q := by
  refine ⟨A,⟨A.sq,by rw [rule_one]; exact h₁,by
    rw [rule_two]; exact Submodule.add_mem _ h₂ (Submodule.smul_mem _ _ h₁),?_⟩,hb⟩
  intro i j k he
  have ha := congrArg (firstEval E.a) he
  simp only [rule,binRow,map_add,map_smul,map_sub,firstEval_tensor,E.az,E.ax,E.ay,sub_zero,
    zero_smul,one_smul,smul_zero,zero_add,map_zero] at ha
  have hk := (smul_eq_zero.mp ha).resolve_right E.ny
  rw [hk,zero_smul,add_zero] at he
  have hm := congrArg (fun J => ev E.a (firstEval E.b J)) he
  simp only [map_add,map_smul,map_sub,map_zero,rule,binRow,firstEval_tensor,E.bx,E.bz,
    E.ay,E.ax,E.az,zero_smul,one_smul,smul_zero,zero_add,add_zero,sub_zero,smul_eq_mul,
    mul_zero,mul_one] at hm
  rw [hm,zero_smul,add_zero] at he
  exact ⟨(smul_eq_zero.mp he).resolve_right A.sq.factor.nz,hm,hk⟩

def revB (b c p q : ℂ) := 1 + K b p q/(p*(p*c-q))
def revC (b c p q : ℂ) := -σ b p q/(p*(p*c-q))
def revQ (b c p q : ℂ) := -(p+σ b p q)/(p*c-q)

structure Reflect (b c p q b' c' q' a m t : ℂ) : Prop where
  inv : a*p = 1
  ratio : p*m = σ b p q
  small : c-t-m = b
  big : c-b'*t-a*m = a
  cross : c'*t = -m*a
  third : σ b' p q' * a * t = -c
  nt : t ≠ 0
  tilt : b' ≠ 1

namespace Chart
variable (D : Chart h z E b c p q)
include D

lemma reflection : Reflect b c p q (revB b c p q) (revC b c p q) (revQ b c p q)
    p⁻¹ (σ b p q / p) ((p*c-q)/p) := by
  have hp := D.np
  have hd := D.pc
  refine ⟨inv_mul_cancel₀ hp,mul_div_cancel₀ _ hp,?_,?_,?_,?_,div_ne_zero hd hp,?_⟩
  · unfold σ
    field_simp
    ring
  · have hh : K b p q/(p*(p*c-q))*((p*c-q)/p) = K b p q/(p*p) := by field_simp
    rw [revB,add_mul,hh]
    unfold K σ
    field_simp
    ring
  · unfold revC
    field_simp
  · unfold revQ revB σ K
    field_simp
    ring
  unfold revB
  exact fun hh => div_ne_zero D.K_ne (mul_ne_zero hp hd) (add_eq_left.mp hh)

lemma avoid (hq : q = 1) : c ≠ b-1 := D.no_cycle hq

end Chart

namespace Reflect
variable (R : Reflect b c p q b' c' q' a m t)
include R

lemma an : a ≠ 0 := left_ne_zero_of_mul (R.inv.trans_ne one_ne_zero)

lemma x_frame (E : Axes z) :
    ∃ (F : Axes (t • z)), F.a = E.b ∧ F.b = p • E.a ∧
      F.x = a • (E.y + m • z) ∧ F.y = X E c := by
  have hn := smul_ne_zero R.nt E.nz
  have h₁ : ev (p • E.a) (a • (E.y + m • z)) = 1 := by
    rw [ev_comm,map_smul,ev_comm _ E.a,map_smul,map_add,map_smul,E.ay,E.az,smul_zero,add_zero,
      smul_eq_mul,smul_eq_mul,mul_one,mul_comm,R.inv]
  have h₂ : ev (p • E.a) (X E c) = 0 := by
    rw [ev_comm,map_smul,read_X,E.xa,E.za,mul_zero,add_zero,smul_zero]
  have h₃ : ev (p • E.a) (t • z) = 0 := by
    rw [ev_comm,map_smul,ev_comm _ E.a,map_smul,E.az,smul_zero,smul_zero]
  obtain ⟨F,hb,ha,hx,hy⟩ := Axes.of_dual hn h₁ h₂ h₃
    (by rw [map_smul,map_add,map_smul,E.by0,E.bz,smul_zero,add_zero,smul_zero])
    (by rw [X,map_add,map_smul,E.bx,E.bz,smul_zero,add_zero])
    (by rw [map_smul,E.bz,smul_zero] : ev E.b (t • z) = 0)
  exact ⟨F,ha,hb,hx,hy⟩

lemma bigW (E : Axes z) {F : Axes (t • z)}
    (hx : F.x = a • (E.y + m • z)) (hy : F.y = X E c) :
    W F b' = -a • smallW E p := by
  have ht := congrArg (fun j : ℂ => j • z) R.big
  have hp := congrArg (fun j : ℂ => j • E.x) R.inv
  rw [W,hx,hy,X,smallW]
  linear_combination (norm := module) ht - hp

lemma littleW (E : Axes z) {F : Axes (t • z)}
    (hx : F.x = a • (E.y + m • z)) (hy : F.y = X E c) :
    smallW F p = -W E b := by
  have ht := congrArg (fun j : ℂ => j • z) R.small
  have hp := congrArg (fun j : ℂ => j • (E.y + m • z)) R.inv
  rw [smallW,hx,hy,X,W]
  linear_combination (norm := module) ht - hp


lemma first_flip (E : Axes z) {F : Axes (t • z)}
    (hx : F.x = a • (E.y + m • z)) (hy : F.y = X E c) :
    flipPair (R₁ F b' c') = (-(a*a)) • R₂ E b p q +
      (a*a*(m+m*m)) • tensorVecQ z z := by
  have h₁ := congrArg (fun j : ℂ => j • tensorVecQ E.x z) R.ratio
  have h₂ := congrArg (fun j : ℂ => j • tensorVecQ (E.y+m • z) z) R.cross
  rw [R₁,R.bigW E hx hy,map_sub,map_smul,flip_tensor,flip_tensor,hx,R₂,smallW]
  simp only [tensor_add_left,tensor_add_right,tensor_sub_left,tensor_scale_left,tensor_scale_right]
    at h₂ ⊢
  linear_combination (norm := module) (a*a) • h₁ - a • h₂

lemma second_flip (E : Axes z) {F : Axes (t • z)}
    (hx : F.x = a • (E.y + m • z)) (hy : F.y = X E c) :
    flipPair (R₂ F b' p q') = -R₁ E b c + (c*(b+m)) • tensorVecQ z z := by
  have h₁ := congrArg (fun j : ℂ => j • tensorVecQ z (E.y+m • z)) R.third
  rw [R₂,R.littleW E hx hy,map_sub,map_smul,flip_tensor,flip_tensor,hx,hy,
    ← neg_one_smul ℂ (W E b),R₁,X,W]
  simp only [tensor_add_left,tensor_add_right,tensor_sub_right,tensor_scale_left,tensor_scale_right]
    at h₁ ⊢
  linear_combination (norm := module) -h₁

lemma reverse_equation (D : Chart h z E b c p q) {F : Axes (t • z)}
    (ha : F.a = E.b) (hx : F.x = a • (E.y + m • z)) (hy : F.y = X E c) :
    Equation (revOp h) (t • z) F b' c' p q' := by
  have hr : ray z = ray (t • z) := (ray_of_mem (smul_ne_zero R.nt E.nz)
    (Submodule.mem_span_singleton.mpr ⟨t,rfl⟩)).symm
  apply toEquation (only_rescale (only_reverse D.law.only) (smul_ne_zero R.nt E.nz) hr) F
  · rw [ha]
    exact D.target
  · rw [flip_relation,R.first_flip E hx hy]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ D.R₂) (Submodule.smul_mem _ _ D.sq.row)
  rw [flip_relation,R.second_flip E hx hy]
  exact Submodule.add_mem _ (Submodule.neg_mem _ D.R₁) (Submodule.smul_mem _ _ D.sq.row)

end Reflect

def scaleZ (c p q : ℂ) := (p*c-q)/p
def turnZ (z : V) (c p q : ℂ) := scaleZ c p q • z
def edgeCost (b c p q : ℂ) :=
  (p-1)*q*(q-1) + p*(b-1)*(b*p-1) + c*p*σ b p q
def revCost (b c q : ℂ) := c*(q-b)+(b-1)^2
def pointCost (b p q : ℂ) := q*(q-b)+b*p*(b-1)

namespace Chart
variable (D : Chart h z E b c p q)
include D

theorem reverse (hf : IsFF1DOpenQ h 14) :
    ∃ F : Axes (turnZ z c p q), F.a = E.b ∧ F.b = p • E.a ∧
      F.x = p⁻¹ • (E.y + (σ b p q/p) • z) ∧ F.y = X E c ∧
      Chart (revOp h) (turnZ z c p q) F (revB b c p q) (revC b c p q) p (revQ b c p q) := by
  obtain ⟨F,ha,hb,hx,hy⟩ := D.reflection.x_frame E
  exact ⟨F,ha,hb,hx,hy,of_outer (D.reflection.reverse_equation D ha hx hy)
    D.reflection.tilt ((isFF1DOpenQ_revOp_iff h _).mpr hf)⟩

lemma pc_turn : p*revC b c p q - revQ b c p q = p/(p*c-q) := by
  have hp := D.np
  have hd := D.pc
  unfold revC revQ
  field_simp
  ring

lemma K_turn : K (revB b c p q) p (revQ b c p q) = p^2*(b-1)/(p*c-q) := by
  have hp := D.np
  have hd := D.pc
  unfold revB revQ K σ
  field_simp
  ring

lemma sigma_turn : σ (revB b c p q) p (revQ b c p q) = -(p^2*c)/(p*c-q) := by
  have hp := D.np
  have hd := D.pc
  unfold revB revQ σ K
  field_simp
  ring

lemma turn_b : revB (revB b c p q) (revC b c p q) p (revQ b c p q) = b := by
  have hp := D.np
  have hd := D.pc
  rw [revB,D.K_turn,D.pc_turn]
  field_simp
  ring

lemma turn_c : revC (revB b c p q) (revC b c p q) p (revQ b c p q) = c := by
  have hp := D.np
  have hd := D.pc
  rw [revC,D.sigma_turn,D.pc_turn]
  field_simp

lemma turn_q : revQ (revB b c p q) (revC b c p q) p (revQ b c p q) = q := by
  have hp := D.np
  have hd := D.pc
  rw [revQ,D.sigma_turn,D.pc_turn]
  field_simp
  ring

lemma pole_reverse :
    p + σ (revB b c p q) p (revQ b c p q) = -p*q/(p*c-q) := by
  have hd := D.pc
  rw [D.sigma_turn]
  field_simp
  ring

lemma cost_reverse :
    edgeCost (revB b c p q) (revC b c p q) p (revQ b c p q) =
      p^3 / (p*c-q)^2 * revCost b c q := by
  have hp := D.np
  have hd := D.pc
  rw [edgeCost,D.sigma_turn]
  unfold revB revC revQ σ K revCost
  field_simp
  ring

lemma cost_iff :
    edgeCost (revB b c p q) (revC b c p q) p (revQ b c p q) = 0 ↔ revCost b c q = 0 := by
  rw [D.cost_reverse,mul_eq_zero]
  exact or_iff_right (div_ne_zero (pow_ne_zero _ D.np) (pow_ne_zero _ D.pc))

lemma choose_pole (hc : p+σ b p q = 0) :
    p + σ (revB b c p q) p (revQ b c p q) ≠ 0 := by
  have hq : q ≠ 0 := by
    intro hq
    apply mul_ne_zero (sub_ne_zero.mpr D.tilt) D.np
    unfold σ at hc
    linear_combination hq - hc
  rw [D.pole_reverse]
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr D.np) hq) D.pc

lemma q_one (he : q = 1) :
    revQ b c p q ≠ 1 ∧ edgeCost b c p q ≠ 0 := by
  have hn := D.avoid he
  have hp := D.np
  have hd := D.pc
  have hs := D.sig
  constructor
  · intro hy
    rw [revQ,div_eq_iff hd] at hy
    apply mul_ne_zero hp (sub_ne_zero.mpr hn)
    unfold σ at hy
    linear_combination -hy
  rw [show edgeCost b c p q = p*σ b p q*(c-(b-1)) by rw [he]; unfold edgeCost σ; ring]
  exact mul_ne_zero (mul_ne_zero hp hs) (sub_ne_zero.mpr hn)

end Chart
end Twin


namespace Twin
variable {E : Axes z} {b c p q : ℂ}

structure Exceptional (b c p q t : ℂ) : Prop where
  nt : t ≠ 0
  ratio : b*t = q
  diag : p*c-q = -t
  cost : K b p q = -t*σ b p q

lemma cost_eq (he : revCost b c q = 0) (p : ℂ) :
    (b-q)*edgeCost b c p q = -(p-1)*(q-1)*pointCost b p q := by
  unfold edgeCost pointCost σ
  unfold revCost at he
  linear_combination -p*(q-b*p)*he

lemma Chart.different (D : Chart h z E b c p q) (he : revCost b c q = 0) :
    q ≠ 1 ∧ b ≠ q := by
  unfold revCost at he
  constructor
  · intro hx
    rw [hx] at he
    apply mul_ne_zero (sub_ne_zero.mpr D.tilt) (sub_ne_zero.mpr (D.avoid hx))
    linear_combination -he
  intro hx
  rw [← hx,sub_self,mul_zero,zero_add] at he
  exact pow_ne_zero 2 (sub_ne_zero.mpr D.tilt) he

lemma Chart.exceptional (D : Chart h z E b c p q)
    (he : revCost b c q = 0) (hf : edgeCost b c p q = 0) : Exceptional b c p q (q/b) := by
  obtain ⟨hq,_⟩ := D.different he
  have hh := cost_eq he p
  rw [hf,mul_zero] at hh
  have hg := (mul_eq_zero.mp hh.symm).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr D.gap)) (sub_ne_zero.mpr hq))
  unfold pointCost at hg
  have hb : b ≠ 0 := by
    intro hb
    subst b
    have hn : q ≠ 0 := by simpa only [σ,zero_mul,sub_zero] using D.sig
    exact mul_ne_zero hn hn (by simpa using hg)
  have hn : q ≠ 0 := by
    intro hn
    rw [hn,zero_mul,zero_add] at hg
    exact mul_ne_zero (mul_ne_zero hb D.np) (sub_ne_zero.mpr D.tilt) hg
  refine ⟨div_ne_zero hn hb,mul_div_cancel₀ _ hb,?_,?_⟩
  · apply mul_left_cancel₀ hb
    rw [mul_neg,mul_div_cancel₀ _ hb]
    apply mul_left_cancel₀ (sub_ne_zero.mpr D.tilt)
    unfold revCost at he
    linear_combination c * hg - q * he
  apply mul_left_cancel₀ hb
  rw [← mul_assoc,mul_neg,mul_div_cancel₀ _ hb]
  unfold K σ
  linear_combination hg

end Twin

end
end G10
end QR3
end PU2
