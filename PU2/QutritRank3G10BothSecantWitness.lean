module

public import PU2.QutritRank3G10BothSecantRank
public import PU2.QutritRank3G10BothSecantObstruction

@[expose] public section


/-!
# From a nonzero extension to a common successor

Each last contraction has the same three visible output rows up to
one common scalar. The remaining invisible freedom need not be
lifted. In the unique-predecessor case the local equations force
the binary slope to be zero or one fixed nonzero candidate.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module QSkew
namespace Twin
open Secant Homogeneous
variable {E : Axes z} {b c p q i j s : ℂ} {θ a d e o : V}

def costY (E : Axes z) (p q : ℂ) (d : V) := ev (lam E p q) d - ev E.y d

def letterLine (E : Axes z) (b c p q s i : ℂ) (t d : V) :=
  Line (ev E.x t) (ev E.y t) (ev E.y t - ev E.x t) (ev (W E b) d) (costY E p q d)
    (ev E.y d) b c p q s i

structure Pick (h : TwoQuditOp 3) (z : V) (E : Axes z) (b c p q s i : ℂ)
    (θ o u v t d : V) : Prop where
  sel : Slice h z E b c p q s i θ
  nz : o ≠ 0
  norm : ev θ d = 1
  left : u ∈ pred h o
  mid : v ∈ pred h o
  right : t ∈ pred h o
  zu : ev z u = 0
  zt : ev z t = 0
  eq : d = p • v + q • u
  vw : ev (W E b) v = c*ev E.x u
  vy : ev E.y v + (b-1)*ev E.y u = ev (lam E p q) v + p*c*ev E.x u
  probe : letterLine E b c p q s i t d
  fixed : letterLine E b c p q s 0 t d

section Linear
variable {F : Type} [Ring F] [Algebra ℂ F] {TX TY TW P H RY : F}

lemma Line.map (f : F →ₗ[ℂ] ℂ) (L : Line TX TY TW P H RY b c p q s i) :
    Line (f TX) (f TY) (f TW) (f P) (f H) (f RY) b c p q s i := by
  have h₁ := congrArg f L.fst
  have h₂ := congrArg f L.snd
  simp only [map_smul,map_add,map_zero] at h₁ h₂
  exact ⟨h₁,h₂⟩

end Linear


section Rows
local notation "gX" => gen h E.x
local notation "gY" => gen h E.y
local notation "gZ" => gen h z
local notation "atU" => fun Φ => atom h 1 (takeU h 1 E Φ)
local notation "atV" => fun Φ => atom h 1 (takeV h 1 E Φ)
local notation "atT" => fun Φ => atom h 1 (takeT h 1 E Φ)
local notation "atL" => fun Φ => atom h 1 (takeL h 1 E Φ)
local notation "atR" => fun Φ => atom h 1 (takeR h 1 E Φ)
local notation "atS" => fun Φ => atom h 1 (take4 h 1 E E.x E.y Φ)

lemma observed_rows (D : Chart h z E b c p q) (Φ : GS h 5) :
    ScalarRows gX gY gZ (atU Φ) (atV Φ) (atT Φ) (atL Φ) (atR Φ) (atS Φ) b c p q := by
  simp only [takeU,takeV,takeR,takeT,takeL,take_atom]
  exact sites D.law.laws (atom h 5 Φ)

lemma observed_line (Φ : GS h 5) (D : Chart h z E b c p q)
    (hh : TestsAt gX gY gZ (atT Φ) (atL Φ) (atR Φ) (b*s-q) b c p q (p-s) i) :
    letterLine E b c p q s i (asLetter h (takeT h 1 E Φ)) (asLetter h (takeR h 1 E Φ)) := by
  have hm := ((observed_rows D Φ).line hh).map (observe h)
  simp only [HRow,← gen_W,← gen_lam,map_sub,observe_gen] at hm
  exact hm

lemma observed_eq (D : Chart h z E b c p q) (Φ : GS h 5) :
    asLetter h (takeR h 1 E Φ) =
    p • asLetter h (takeV h 1 E Φ) + q • asLetter h (takeU h 1 E Φ) := by
  rw [← map_smul (asLetter h) p,← map_smul (asLetter h) q,← map_add (asLetter h)]
  apply congrArg (asLetter h)
  apply atom_inj h 1
  rw [map_add,map_smul,map_smul]
  exact Rows.R_eq (observed_rows D Φ)

lemma vy_alt {F : Type} [Ring F] [Algebra ℂ F] {X Y Z U V T L R S : F}
    (H : ScalarRows X Y Z U V T L R S b c p q) :
    V*Y + (b-1) • (U*Y) = V*Secant.lam X Z p q + (p*c) • (U*X) := by
  have he := Rows.vy H
  rw [Rows.S_eq H,one_smul,sub_mul,add_mul,smul_mul_assoc] at he
  linear_combination (norm := module) he

lemma Slice.witness (J : Slice h z E b c p q s i θ) {Φ : GS h 6}
    (hΦ : Φ ∈ D h 6 (plane E c p s i)) (hn : Φ ≠ 0) :
    ∃ u v t d, Pick h z E b c p q s i θ (asLetter h (sample h 1 E θ Φ)) u v t d := by
  obtain ⟨o,Ψ,rfl,ho,hΨ,he,hu,hv,ht⟩ := J.preimage hΦ hn
  have H := observed_rows J.chart Ψ
  have h₁ := congrArg (observe h) (Rows.uz H)
  have h₂ := congrArg (observe h) (Rows.tz H)
  have h₃ := congrArg (observe h) (Rows.vw H)
  have h₄ := congrArg (observe h) (vy_alt H)
  simp only [← gen_W,← gen_lam,map_add,map_smul,observe_gen,map_zero,smul_eq_mul] at h₁ h₂ h₃ h₄
  obtain ⟨ha,hb⟩ := actual J.chart J.chord hΨ
  simp only [rowT,rowL,rowR,← take_atom] at ha hb
  exact ⟨_,_,_,_,J,ho,(sample_at _ _ _).symm.trans he,hu,hv,ht,h₁,h₂,observed_eq J.chart Ψ,
    h₃,h₄,observed_line Ψ J.chart ha,observed_line Ψ J.chart hb⟩

end Rows


namespace Pick
variable (H : Pick h z E b c p q s i θ o u v t d)
include H

lemma cost : ev (W E b) d = (p*c-q)*ev E.x u + q*ev E.y u ∧
    costY E p q d = -p*ev (W E b) d + K b p q*ev E.y u := by
  have he := H.vw
  have hh := H.vy
  have hu : ev (W E b) u = ev E.y u - ev E.x u := by rw [read_W,H.zu,mul_zero,sub_zero]
  have h₀ : ev (lam E p q) u = p*ev E.x u := by rw [read_lam,H.zu,mul_zero,add_zero]
  rw [costY,H.eq]
  simp only [map_add,map_smul,smul_eq_mul,hu,h₀,K]
  constructor
  · linear_combination p*he
  linear_combination p*p*he - p*hh

lemma two_zero (hx : ev E.x u = 0) (hy : ev E.y u = 0) : u = 0 :=
  physical_eq E (hx.trans (map_zero _).symm) (hy.trans (map_zero _).symm)
    (H.zu.trans (map_zero _).symm)

lemma u_ne : u ≠ 0 := by
  intro hu
  obtain ⟨ha,hb⟩ := H.cost
  rw [hu,map_zero,map_zero,mul_zero,mul_zero,add_zero] at ha
  have hn := H.norm
  rcases H.sel.mode with ⟨hθ,_⟩|⟨hs,hθ,J⟩
  · rw [hθ,ha] at hn
    exact zero_ne_one hn
  rw [hθ] at hn
  rw [ha,hu,map_zero,mul_zero,mul_zero,add_zero] at hb
  subst s
  have hh := (Line.at_pole H.fixed J.hp J.hc J.hq J.pole).2
  simp only [smul_eq_mul,hn,hb,mul_one,mul_zero,add_zero] at hh
  exact mul_ne_zero J.hc J.hp hh

lemma ux_zero (ho : ray o = ray E.b) : ev E.x u = 0 ∧ ev E.x t = 0 := by
  have hu := H.left
  have ht := H.right
  rw [pred_ray_eq h ho,H.sel.chart.tail,LinearMap.mem_ker,read_X,H.zu,mul_zero,add_zero] at hu
  rw [pred_ray_eq h ho,H.sel.chart.tail,LinearMap.mem_ker,read_X,H.zt,mul_zero,add_zero] at ht
  exact ⟨hu,ht⟩

lemma proportional (ho : ray o ≠ ray E.b) :
    ∃ a b r : ℂ, v = a • u ∧ t = b • u ∧ d = r • u := by
  have ht : finrank ℂ (pred h o) ≤ 1 := by
    by_contra! he
    exact ho (H.sel.chart.unique_pred H.nz he)
  have h₁ := H.mid
  have h₂ := H.right
  rw [line_rank ht H.u_ne H.left] at h₁ h₂
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp h₁
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp h₂
  exact ⟨a,b,p*a+q,ha.symm,hb.symm,by rw [H.eq,← ha,smul_smul,add_smul]⟩

lemma pole_false (hs : s = 0) (hθ : θ = E.y) (J : Pole b c p q i) : False := by
  subst s
  have hh := (Line.at_pole H.fixed J.hp J.hc J.hq J.pole).1
  have hu : ev E.x u ≠ 0 := by
    intro hx
    have hf := H.cost.1
    rw [hh,hx,mul_zero,zero_add] at hf
    exact H.u_ne (H.two_zero hx ((mul_eq_zero.mp hf.symm).resolve_left J.hq))
  obtain ⟨a,b',r,hv,_,hd⟩ := H.proportional (fun he => hu (H.ux_zero he).1)
  have hn := H.norm
  rw [hθ,hd,map_smul,smul_eq_mul] at hn
  rw [hd,map_smul,smul_eq_mul] at hh
  have hw := (mul_eq_zero.mp hh).resolve_left (left_ne_zero_of_mul (hn.trans_ne one_ne_zero))
  have ht := H.vw
  rw [hv,map_smul,hw,smul_zero] at ht
  exact mul_ne_zero J.hc hu ht.symm

lemma ordinary : ev (W E b) d = 1 ∧ Independent b c p q s i := by
  rcases H.sel.mode with ⟨hθ,J⟩|⟨hs,hθ,J⟩
  · exact ⟨hθ ▸ H.norm,J⟩
  exact (H.pole_false hs hθ J).elim

lemma ux_ne (ho : ray o ≠ ray E.b) : ev E.x u ≠ 0 := by
  intro hx
  obtain ⟨a,_,_,hv,_,_⟩ := H.proportional ho
  have hy : ev E.y u ≠ 0 := fun hy => H.u_ne (H.two_zero hx hy)
  have hw := H.vw
  rw [hv,map_smul,smul_eq_mul,read_W,H.zu,mul_zero,sub_zero,hx,sub_zero,mul_zero] at hw
  have ha := (mul_eq_zero.mp hw).resolve_right hy
  have he := H.vy
  rw [hv,ha,zero_smul,map_zero,map_zero,hx,mul_zero,zero_add,zero_add] at he
  exact mul_ne_zero (sub_ne_zero.mpr H.sel.chart.tilt) hy he

lemma ray_eq (ho : ray o ≠ ray E.b) {j : ℂ} (hy : ev E.y u = j * ev E.x u) :
    j ≠ 1 ∧ (j = 0 ∨ (b-1)*(j-1) = c*(p-1)) ∧ ev E.y d = j/(j-1) := by
  obtain ⟨a,_,r,hv,_,hd⟩ := H.proportional ho
  have hx := H.ux_ne ho
  have ht := H.vw
  have ht' := H.vy
  have hr := H.ordinary.1
  rw [hv,map_smul,smul_eq_mul,read_W,H.zu,mul_zero,sub_zero,hy] at ht
  rw [hv,map_smul,map_smul,smul_eq_mul,smul_eq_mul,read_lam,H.zu,mul_zero,add_zero,hy] at ht'
  rw [hd,map_smul,smul_eq_mul,read_W,H.zu,mul_zero,sub_zero,hy] at hr
  have hj : j ≠ 1 := by
    intro he
    rw [he,one_mul,sub_self,mul_zero] at hr
    exact zero_ne_one hr
  refine ⟨hj,?_,?_⟩
  · have hh : j*((b-1)*(j-1)-c*(p-1)) = 0 := by
      apply mul_right_cancel₀ hx
      linear_combination (j-1)*ht' - (j-p)*ht
    exact (mul_eq_zero.mp hh).imp_right sub_eq_zero.mp
  rw [hd,map_smul,smul_eq_mul,hy,eq_div_iff (sub_ne_zero.mpr hj)]
  linear_combination j*hr

lemma slope (ho : ray o ≠ ray E.b) :
    ∃ j : ℂ, j ≠ 1 ∧ (j = 0 ∨ (b-1)*(j-1) = c*(p-1)) ∧ ev E.y d = j/(j-1) ∧
      ev E.y u = j*ev E.x u ∧ ev E.y t = j*ev E.x t := by
  let j := ev E.y u / ev E.x u
  have he : ev E.y u = j * ev E.x u := (div_mul_cancel₀ _ (H.ux_ne ho)).symm
  obtain ⟨hj,hh,hd⟩ := H.ray_eq ho he
  obtain ⟨_,b',_,_,ht,_⟩ := H.proportional ho
  exact ⟨j,hj,hh,hd,he,by rw [ht,map_smul,map_smul,smul_eq_mul,smul_eq_mul,he]; ring⟩


omit H in
lemma evaluate {α x₀ y₀ : ℂ} (F : ev (W E b) d = 1)
    (tx : ev E.x t = x₀ * α) (ty : ev E.y t = y₀ * α) (hh : letterLine E b c p q s j t d) :
    obstructionAt b c p q s x₀ y₀ α j = 0 := by
  have ht := hh.fst
  simp only [tx,ty,F,smul_eq_mul] at ht
  unfold obstructionAt firstCoeff
  linear_combination ht

lemma obey {α x₀ y₀ μ : ℂ} (tx : ev E.x t = x₀ * α) (ty : ev E.y t = y₀ * α)
    (hm : μ ≠ 0 → ev E.y d = μ) : ¬ Reject b c p q s x₀ y₀ μ i := by
  intro hh
  apply hh α _ (evaluate H.ordinary.1 tx ty H.probe)
  refine ⟨evaluate H.ordinary.1 tx ty H.fixed,?_⟩
  intro he hn
  have ht := H.fixed.snd
  simp only [tx,ty,hm hn,he,k₀,smul_eq_mul,sub_zero] at ht
  unfold secondCoeff
  linear_combination ht

lemma vertical (hh : Reject b c p q s 0 1 0 i) : ray o ≠ ray E.b := by
  intro he
  exact H.obey (α := ev E.y t) (by rw [(H.ux_zero he).2,zero_mul]) (one_mul _).symm
    (fun hn => (hn rfl).elim) hh

lemma force_terminal (hv : Reject b c p q s 0 1 0 i)
    (he : ∀ j, j ≠ 0 → (b-1)*(j-1) = c*(p-1) → Reject b c p q s 1 j (j/(j-1)) i) :
    ray o = ray (Q E b p q) ∧ ¬ Reject b c p q s 1 0 0 i := by
  have hn := H.vertical hv
  obtain ⟨j,_,hj,hd,hu,ht⟩ := H.slope hn
  have hr : ¬ Reject b c p q s 1 j (j/(j-1)) i :=
    H.obey (one_mul _).symm ht (fun _ => hd)
  have hz : j = 0 := by
    by_contra hh
    exact hr (he j hh (hj.resolve_left hh))
  subst j
  rw [zero_mul] at hu
  rw [zero_div] at hr
  refine ⟨?_,hr⟩
  have hh := ray_of_mem H.u_ne (two_cuts_line E.nb E.yb E.zb E.forms.bc hu H.zu)
  have h₂ : o ∈ succ h E.b := ray_edge H.left hh rfl
  rw [H.sel.chart.only_Q] at h₂
  exact ray_of_mem H.nz h₂

end Pick

def Selected (b c p q s i : ℂ) :=
  Reject b c p q s 0 1 0 i ∧
    ∀ j, j ≠ 0 → (b-1)*(j-1) = c*(p-1) → Reject b c p q s 1 j (j/(j-1)) i

lemma PencilData.selected (J : PencilData b c p q s) (hg : A₀ b c p q s 0 ≠ 0 ∨ s = 0) :
    ∀ᶠ i in Filter.cofinite, Selected b c p q s i := by
  by_cases hh : ∃ j : ℂ, j ≠ 0 ∧ (b-1)*(j-1) = c*(p-1)
  · obtain ⟨j,hj,he⟩ := hh
    filter_upwards [J.at_axis hg,J.second_ray hj he] with i hv hi
    refine ⟨hv,?_⟩
    intro k _ hk
    have h₁ := mul_left_cancel₀ (sub_ne_zero.mpr J.tilt) (hk.trans he.symm)
    rw [sub_left_inj.mp h₁]
    exact hi
  filter_upwards [J.at_axis hg] with i hi
  exact ⟨hi,fun j hj he => (hh ⟨j,hj,he⟩).elim⟩

theorem ordinary_six (J : Slice h z E b c p q s i θ)
    (H : Selected b c p q s i) (hr : Reject b c p q s 1 0 0 i) :
    D h 6 (plane E c p s i) = ⊥ := by
  apply eq_bot_iff.mpr
  intro Φ hΦ
  by_contra hn
  have ht : Φ ≠ 0 := fun he => hn (by rw [he]; exact Submodule.zero_mem _)
  obtain ⟨_,_,_,_,P⟩ := J.witness hΦ ht
  exact (P.force_terminal H.1 H.2).2 hr

theorem pole_six (J : Slice h z E b c p q 0 i E.y)
    (he : Pole b c p q i) :
    D h 6 (plane E c p 0 i) = ⊥ := by
  apply eq_bot_iff.mpr
  intro Φ hΦ
  by_contra hn
  have ht : Φ ≠ 0 := fun he => hn (by rw [he]; exact Submodule.zero_mem _)
  obtain ⟨_,_,_,_,P⟩ := J.witness hΦ ht
  exact P.pole_false rfl rfl he

end Twin


namespace Twin
open Filter Homogeneous
variable {E : Axes z} {b c p q s i : ℂ} {θ : V}

lemma ordinary_seven (J : Slice h z E b c p q s i θ) (H : Selected b c p q s i) :
    D h 7 (plane E c p s i) = ⊥ := by
  apply eq_bot_iff.mpr
  intro Φ hΦ
  change Φ = 0
  apply J.injective_six hΦ
  apply J.chart.terminal_zero
  apply mem_first.mpr
  intro t
  let f := sample h 2 E θ Φ
  let v := unitV (t 0)
  have hh : letter f.val t = asLetter h (rightCut h 1 v f) := by
    rw [← tail_val,tail_at]
    funext k
    change f.val (Fin.cons k t) = f.val (Fin.snoc ![k] (t 0))
    apply congrArg f.val
    funext j
    fin_cases j <;> rfl
  change letter f.val t ∈ _
  rw [hh]
  unfold f
  rw [← sample_tail]
  by_cases he : rightCut h 6 v Φ = 0
  · rw [he,map_zero,map_zero]
    exact Submodule.zero_mem _
  obtain ⟨_,_,_,_,P⟩ := J.witness (Secant.right_mem hΦ v) he
  exact (ray_le_iff _ _).mp (P.force_terminal H.1 H.2).1.le

lemma Chart.dimensions (D : Chart h z E b c p q) :
    dim h 5 ≤ 2 ∧ dim h 6 = 0 ∧ hilb h 5 = 16 := by
  have ht := five_bound D
  have h₀ := hilb_growth h 4
  rw [show 4+1 = 5 from rfl,D.sq.bounds.g4] at h₀
  have h₅ := D.sq.bounds.g5
  refine ⟨ht,?_,by omega⟩
  obtain ⟨s,hs,J,hc,ha⟩ := ((generic_slice D).and D.generic_data).exists
  obtain ⟨i,hi,he,hx⟩ := (hs.and ((J.selected (.inl ha)).and (J.base_ray ha hc))).exists
  exact (dim_zero_iff _ 6).mpr ⟨_,ordinary_six hi he hx⟩

def KillsAt (h : TwoQuditOp 3) (u v : V) (n : ℕ) : Prop :=
  ∃ l, ev l u = 0 ∧ ev l v ≠ 0 ∧ D h n l = ⊥

theorem Chart.pencil (D : Chart h z E b c p q) (he : edgeCost b c p q ≠ 0) :
    KillsAt h E.b (Q E b p q) 7 ∧
    (revCost b c q = 0 → KillsAt h E.b (Q E b p q) 6) := by
  have hp : p-0 ≠ 0 := by rw [sub_zero]; exact D.np
  have hb (i : ℂ) : ev (plane E c p 0 i) E.b = 0 := by rw [plane,axis_b,neg_zero]
  by_cases hz : den b p q 0 0 = 0
  · obtain ⟨i,h₁,h₂,h₃⟩ := ((generic_chord D hp).and
      ((D.generic_pole hz).and (through_target D))).exists
    have J : Slice h z E b c p q 0 i E.y := ⟨D,h₁,Or.inr ⟨rfl,rfl,h₂⟩⟩
    have h₆ := pole_six J h₂
    exact ⟨⟨_,hb i,h₃,D_vanish_step h (by decide) h₆⟩,fun _ => ⟨_,hb i,h₃,h₆⟩⟩
  have P := D.target_data he hz
  obtain ⟨θ,hθ⟩ := generic_pencil D he
  have hh := hθ.and ((P.selected (.inr rfl)).and (through_target D))
  constructor
  · obtain ⟨i,J,hs,ht⟩ := hh.exists
    exact ⟨_,hb i,ht,ordinary_seven J hs⟩
  intro hr
  obtain ⟨i,⟨J,hs,ht⟩,hx⟩ := (hh.and (P.at_zero_ray rfl hr)).exists
  exact ⟨_,hb i,ht,ordinary_six J hs hx⟩

end Twin

end
end G10
end QR3
end PU2
