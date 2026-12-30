module

public import PU2.QutritRank3G10BinaryCutNormal

@[expose] public section


/-!
# The restrictions on the coefficients of the two charts

A binary target with a predecessor plane forces the two evaluated
rows to be proportional. This detects the exceptional value of the
last coefficient directly. In the other orientation the same
calculation reduces to the nonvanishing of a determinant.
-/

namespace PU2
namespace QR3
namespace G10
open QBranch QBoundary QFront QWord EdgeRank QPoly
open scoped BigOperators Matrix
noncomputable section

variable {h : TwoQuditOp 3} {u v w x y z t : V} {m n : ℕ}

open Module
variable {R S : Pair} {E : Axes z} {d b c p q r : ℂ}

lemma physical_eq (E : Axes z) (hx : ev E.x u = ev E.x v) (hy : ev E.y u = ev E.y v)
    (hz : ev z u = ev z v) : u = v := QSkew.frame_eq E.forms hx hy hz

lemma point_exists (E : Axes z) (u : V) :
    u = E.point (ev E.x u) (ev E.y u) (ev z u) :=
  physical_eq E (E.point_x _ _ _).symm (E.point_y _ _ _).symm (E.point_z _ _ _).symm

lemma ev_diff (x y v : V) : ev (x-y) v = ev x v - ev y v := by
  rw [ev_comm,map_sub,ev_comm v x,ev_comm v y]

lemma target_relation (T : Table h z R S) (hb : 2 ≤ finrank ℂ (pred h v))
    (hr : R ⬝ᵥ tensorVecQ w v ≠ 0) :
    ∃ k : ℂ, ∀ u, S ⬝ᵥ tensorVecQ u v = k * (R ⬝ᵥ tensorVecQ u v) := by
  have hh := perp_rank (pred h v)
  have hr' : lastEval v R ≠ 0 := fun he => hr (by rw [Table.dot_last,he,map_zero])
  have h₁ : lastEval v R ∈ perp (pred h v) := mem_perp.mpr fun u hu =>
    (ev_comm _ _).trans ((T.edge' _ _).mp hu).2.1
  have h₂ : lastEval v S ∈ perp (pred h v) := mem_perp.mpr fun u hu =>
    (ev_comm _ _).trans ((T.edge' _ _).mp hu).2.2
  have h₂l : 2 + finrank ℂ (perp (pred h v)) ≤ 3 := (Nat.add_le_add hb le_rfl).trans hh.le
  have hrank : finrank ℂ (perp (pred h v)) ≤ 1 := by omega
  rw [line_rank hrank hr' h₁] at h₂
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp h₂
  exact ⟨k,fun u => by rw [Table.dot_last,Table.dot_last,← hk,map_smul,smul_eq_mul]⟩

lemma target_exists (E : Axes z) (A : FinCase h) (hb : Branches h E.a) (hp : ¬ SimpleIn h z) :
    ∃ v, ev z v = 0 ∧ ev E.x v ≠ 0 ∧ 2 ≤ finrank ℂ (pred h v) := by
  obtain ⟨v,hv,hz,ht⟩ := branch_out (simpleOut_rev.not.mpr hp)
  rw [Branches,succ_rev] at ht
  refine ⟨v,hz,?_,ht⟩
  intro he
  have hr := ray_of_mem hv (two_cuts_line E.na E.xa E.za E.forms.ac he hz)
  rw [pred_ray_eq h hr] at ht
  exact (by decide : ¬ 2 ≤ 1) (ht.trans (root A E.na hb).rank)

namespace Outer
variable (D : Outer h z E d b c p q r)
include D

lemma c_ne : c ≠ 0 := by
  intro he
  have hr := D.table.fst
  rw [rule,binRow,he,zero_smul,add_zero,← tensor_scale_right,← tensor_scale_right,
    ← tensor_add_right,← tensor_sub_right] at hr
  have ht := D.only.left_test E.bz (E.bx.trans_ne one_ne_zero) hr
  have hm := congrArg (ev E.a) ht
  simp [E.ax,E.az,E.ay] at hm

lemma gap : p ≠ d*d := by
  intro he
  apply no_loop D.only.sq.base.finite (E.point_ne (s := d) (t := 0) (Or.inl one_ne_zero))
  simp [D.edge,readBin,E.point_x,E.point_y,E.point_z,he]

lemma kappa (hp : SimpleIn h z) : d*r - p*c ≠ 0 := by
  intro hk
  have h₁ : tensorVecQ E.a E.b ∈ opKerQ h := by
    simp [D.edge,readBin,E.xa,E.ya,E.za,E.xb,E.yb,E.zb]
  have h₂ : tensorVecQ (E.point c 0 (-d)) E.b ∈ opKerQ h := by
    simp only [D.edge,readBin,E.point_x,E.point_y,E.point_z,E.xb,E.yb,E.zb]
    refine ⟨by ring,by ring,?_⟩
    linear_combination hk
  have hh : E.point c 0 (-d) ∈ pred h E.b := h₂
  rw [line_rank (hp _ E.nb E.zb) E.na h₁] at hh
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hh
  exact D.c_ne (by rw [← E.point_x c 0 (-d),← hk,map_smul,E.xa,smul_zero])

lemma both (hp : ¬ SimpleIn h z) : d*r = p*c := by
  obtain ⟨v,hz,hx,hv⟩ := target_exists E D.only.sq.base D.branch hp
  obtain ⟨k,hk⟩ := target_relation D.table hv (w := E.d)
    (by simp [read_rule,readBin,E.zd,E.xd,D.c_ne,hx])
  have h₁ := hk E.a
  have h₂ := hk E.b
  have h₃ := hk E.d
  simp only [read_rule,readBin,ev_diff,E.za,E.xa,E.ya,E.zb,E.xb,E.yb,E.zd,E.xd,E.yd,hz,
    one_mul,zero_mul,sub_zero,mul_zero,zero_sub,zero_add,add_zero] at h₁ h₂ h₃
  rw [h₁] at h₂ h₃
  apply mul_right_cancel₀ hx
  linear_combination c * h₂ - d * h₃


lemma delta (hp : NoPred h) : b*p - d*q ≠ 0 := by
  intro he
  obtain ⟨X,Z,hv,h₁,h₂⟩ : ∃ X Z : ℂ, (X ≠ 0 ∨ Z ≠ 0) ∧ d*X+b*Z = 0 ∧ p*X+q*Z = 0 := by
    by_cases h₀ : b = 0 ∧ d = 0
    · have hne := D.gap
      rw [h₀.2,zero_mul] at hne
      exact ⟨q,-p,Or.inr (neg_ne_zero.mpr hne),by rw [h₀.1,h₀.2]; ring,by ring⟩
    exact ⟨b,-d,or_iff_not_imp_left.mpr (fun hb => neg_ne_zero.mpr (fun hd => h₀ ⟨not_not.mp hb,hd⟩)),
      by ring,by linear_combination he⟩
  let v := E.point X 0 Z
  have hn : v ≠ 0 := E.point_ne (hv.imp_right Or.inr)
  have ha : E.a ∈ pred h v := by
    simp [mem_pred,D.edge,readBin,v,E.xa,E.ya,E.za,E.point_x,E.point_y,E.point_z]
  have hb : E.b ∈ pred h v := by
    simp [mem_pred,D.edge,readBin,v,E.xb,E.yb,E.zb,E.point_x,E.point_y,E.point_z,h₁,h₂]
  exact (by decide : ¬ 2 ≤ 1) ((rank_of_pair E.phys.ab hb ha).trans (hp _ hn))

lemma unit_of_both (hp : ¬ SimpleIn h z) (hd : d = 0 ∨ d = 1) : d = 1 := by
  rcases hd with h₀ | h₀
  · have he := D.both hp
    rw [h₀,zero_mul,eq_comm,mul_eq_zero] at he
    exact (D.gap (by rw [h₀,zero_mul]; exact he.resolve_right D.c_ne)).elim
  exact h₀

end Outer

lemma product_conflict (H : OnlySquare h z) (E : Axes z) (i j : ℂ)
    (he : tensorVecQ (E.y - i • E.x - j • z) E.y ∈ rowSpaceQ h) : False := by
  have hh := congrArg (ev E.a) (H.right_test E.az (E.ay.trans_ne one_ne_zero) he)
  simp [E.ay,E.ax,E.az] at hh

lemma Outer.sigma (D : Outer h z E 1 b c p q r) (hr : r = p*c) : q-b*p ≠ 0 := by
  intro he
  have ht := (rowSpaceQ h).sub_mem D.table.snd ((rowSpaceQ h).smul_mem p D.table.fst)
  apply product_conflict D.only E p 1
  have h₀ : tensorVecQ (E.y - p • E.x - (1 : ℂ) • z) E.y =
      rule E (E.y-z) p q r - p • rule E E.x 1 b c := by
    rw [sub_eq_zero.mp he,hr]
    simp only [rule,binRow,tensor_sub_left,tensor_scale_left]
    module
  rwa [h₀]

namespace Inner
variable (D : Inner h z E 1 0 c p q r)
include D

lemma both (hp : ¬ SimpleIn h z) : r = p*c := by
  obtain ⟨v,hz,hx,hv⟩ := target_exists E D.only.sq.base D.branch hp
  obtain ⟨k,hk⟩ := target_relation D.table hv (w := E.b)
    (by simp [read_rule,readBin,E.zb,E.xb,hx])
  have h₁ := hk E.a
  have h₂ := hk E.b
  have h₃ := hk E.d
  simp only [read_rule,readBin,ev_diff,E.za,E.xa,E.ya,E.zb,E.xb,E.yb,E.zd,E.xd,E.yd,hz,
    one_mul,zero_mul,sub_zero,mul_zero,zero_sub,zero_add,add_zero] at h₁ h₂ h₃
  rw [h₁] at h₂ h₃
  apply mul_right_cancel₀ hx
  linear_combination c * h₂ - h₃

lemma q_ne (hp : NoPred h ∨ ¬ SimpleIn h z) : q ≠ 0 := by
  intro hq
  rcases hp with hp | hp
  · have h₁ : E.a ∈ pred h E.d := by
      simp [mem_pred,D.edge,readBin,E.xa,E.ya,E.za,E.xd,E.yd,E.zd]
    have h₂ : E.b ∈ pred h E.d := by
      simp [mem_pred,D.edge,readBin,E.xb,E.yb,E.zb,E.xd,E.yd,E.zd,hq]
    exact (by decide : ¬ 2 ≤ 1) ((rank_of_pair E.phys.ab h₂ h₁).trans (hp _ E.nd))
  have ht := (rowSpaceQ h).sub_mem D.table.snd ((rowSpaceQ h).smul_mem p D.table.fst)
  apply product_conflict D.only E 1 p
  have h₀ : tensorVecQ (E.y - (1 : ℂ) • E.x - p • z) E.y =
      rule E (E.y-E.x) p q r - p • rule E z 1 0 c := by
    rw [hq,D.both hp]
    simp only [rule,binRow,tensor_sub_left,tensor_scale_left]
    module
  rwa [h₀]

end Inner

end
end G10
end QR3
end PU2
